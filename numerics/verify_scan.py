"""Discrete scan with bounded range noise, for the scene of Section 9.
Rays on a square grid of bearings of step tan(dalpha) in the disc D; each ray
gets its true first-hit range, plus noise uniform in [-drho, drho]; a return is
classified as ground when |rho - h~ sqrt(1+|y|^2)| <= tau0, where h~ = max rho~/sqrt(1+|y|^2)
is the measured altitude (Remark 2.2, |h~ - h*| <= drho) and tau0 = drho (1 + sqrt(1+R_D^2))
covers both the range noise and the altitude error, so that no true ground return is rejected.
J~(z) = dy^2 * #{ground returns y : p + h~ R(phi) y in K} is minimised over the
grid of Table 2, and gamma = sup |J~ - J| over that grid is compared with the
bound 2 gamma / c0 of Theorem 5.2."""
import numpy as np, shapely
from shapely.geometry import Point
from scene import BLOCKS, UNMAPPED, P_STAR, H_STAR, FOV_HALF, K, E, rigid

C0 = 5.938e-3      # contact margin c0 of Section 9 (norm |.|_ell, ell = 10 m)
ELL = 10.0
R = np.tan(FOV_HALF)
prisms = [(np.array(b.exterior.coords)[:-1], H) for b, H in BLOCKS + UNMAPPED]
polys = []
for V, H in prisms:
    if np.sum(V[:, 0] * np.roll(V[:, 1], -1) - np.roll(V[:, 0], -1) * V[:, 1]) < 0:
        V = V[::-1]
    polys.append((V, H))
footprints = [V for V, _ in polys[:len(BLOCKS)]]


def first_hit(y):
    """ray parameter mu of the first hit (1 = ground) for bearings y (n,2), phi* = 0."""
    d = H_STAR * y
    best = np.ones(len(y))
    for V, H in polys:
        lo = np.zeros(len(y)); hi = np.full(len(y), np.inf)
        for a, b in zip(V, np.roll(V, -1, 0)):
            e = b - a; n = np.array([e[1], -e[0]])
            num = n @ (a - P_STAR); den = d @ n
            with np.errstate(divide="ignore", invalid="ignore"):
                t = num / den
            hi = np.where(den > 0, np.minimum(hi, t), hi)
            lo = np.where(den < 0, np.maximum(lo, t), lo)
            hi = np.where((den == 0) & (num < 0), -1.0, hi)
        mu = np.maximum(lo, 1 - H / H_STAR)
        hit = (mu <= np.minimum(hi, 1.0)) & (lo <= hi)
        best = np.where(hit & (mu < best), mu, best)
    return best


def in_K(x):
    inside = np.zeros(len(x), bool)
    for V in footprints:
        ok = np.ones(len(x), bool)
        for a, b in zip(V, np.roll(V, -1, 0)):
            e = b - a
            ok &= (e[0] * (x[:, 1] - a[1]) - e[1] * (x[:, 0] - a[0])) >= 0
        inside |= ok
    return inside


# grid of poses of Table 2
dps = np.round(np.arange(-0.6, 0.6001, 0.025), 6)
dphis = np.deg2rad(np.round(np.arange(-0.5, 0.5001, 0.05), 6))
# exact J on the grid (area functional)
J = np.empty((len(dps), len(dps), len(dphis)))
for i, a in enumerate(dps):
    for j, b in enumerate(dps):
        for k, c in enumerate(dphis):
            J[i, j, k] = rigid(E, (a, b, c)).intersection(K).area / H_STAR**2


def run(dalpha_deg, drho, seed=0):
    rng = np.random.default_rng(seed)
    dy = np.tan(np.deg2rad(dalpha_deg))
    g = np.arange(-R, R + dy / 2, dy)
    Y1, Y2 = np.meshgrid(g, g)
    y = np.stack([Y1.ravel(), Y2.ravel()], 1)
    y = y[(y**2).sum(1) < R**2]
    s = np.sqrt(1 + (y**2).sum(1))
    rho = first_hit(y) * H_STAR * s + rng.uniform(-drho, drho, len(y))
    h_t = (rho / s).max()
    tau0 = drho * (1 + np.sqrt(1 + R**2))
    ground = np.abs(rho - h_t * s) <= tau0
    lost = int(((first_hit(y) == 1) & ~ground).sum())
    yg = y[ground]
    # only returns whose ground point may cross the boundary of K matter
    x0 = P_STAR + H_STAR * yg
    dist = shapely.distance(shapely.points(x0), K.boundary)
    yb = yg[dist < 1.6]
    Jt = np.empty_like(J)
    for k, c in enumerate(dphis):
        Rm = np.array([[np.cos(c), -np.sin(c)], [np.sin(c), np.cos(c)]])
        base = h_t * yb @ Rm.T
        for i, a in enumerate(dps):
            for j, b in enumerate(dps):
                Jt[i, j, k] = dy**2 * in_K(P_STAR + np.array([a, b]) + base).sum()
    gamma = np.abs(Jt - J).max()
    idx = np.argwhere(Jt == Jt.min())
    errs = [np.sqrt(dps[i]**2 + dps[j]**2 + (ELL * dphis[k])**2) for i, j, k in idx]
    return len(y), h_t - H_STAR, gamma, max(errs), len(idx), lost


print(" dalpha[deg]  drho[m]   rays   lost  h~-h*   gamma      max err [m]  #argmin  2gamma/c0")
for da in (0.4, 0.2, 0.1):
    for dr in (0.05, 0.2):
        n, dh, gam, err, na, lost = run(da, dr)
        print(f"   {da:4.2f}      {dr:4.2f}  {n:7d}  {lost:4d}  {dh:+.3f}  {gam:.3e}   {err:.3f}      {na:4d}    {2*gam/C0:.3f}")
