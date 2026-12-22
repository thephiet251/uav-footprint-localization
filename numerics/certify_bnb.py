"""Certified branch and bound for the pose (Algorithm 1 and Table 5).

Data: the discrete scans of verify_scan.py (rays on a square grid of bearings,
range noise uniform in [-drho, drho], measured altitude h~), optionally with a
tilt error of the sensor, so that the true bearing y' of the ray recorded as y
satisfies |y' - y| <= eps.  A return is accepted as ground when
|rho~ - h~ s| <= tau0, s = sqrt(1 + |y|^2).  Let e_K(x) = dist(x, complement of K)
be the depth of x in K.  At the true pose every accepted return has depth at most
    d(y) = (tau0 + drho + hbar eps) |y| / s + hbar eps,   hbar = h~ + delta_h   (Lemma 8.1).
A cell with centre z_c and half-widths (a, a, b) is kept when no return has a depth
larger than d(y) + sqrt(2) a + 2 h~ |y| sin(b/2) at the pose z_c (Lemma 8.2).
The search box is NOT centred at the true pose.
Errors are measured in |z|_ell^2 = |dp|^2 + ell^2 dphi^2, ell = 10 m."""
import sys
import numpy as np
from scene import BLOCKS, UNMAPPED, P_STAR, H_STAR, FOV_HALF, E, rigid, K

ELL = 10.0
R = np.tan(FOV_HALF)
S_D = np.sqrt(1 + R**2)
# search box: centre relative to z* and half-widths
BOX_C = np.array([1.7, -2.3, np.deg2rad(0.9)])
BOX_P, BOX_PHI = 24.0, np.deg2rad(20.0)


def ccw(poly):
    V = np.array(poly.exterior.coords)[:-1]
    s = np.sum(V[:, 0] * np.roll(V[:, 1], -1) - np.roll(V[:, 0], -1) * V[:, 1])
    return V if s > 0 else V[::-1]


def halfplanes(polys):
    """outward normals and offsets of the edges: K_j = {n x <= c}"""
    out = []
    for g in polys:
        V = ccw(g); e = np.roll(V, -1, 0) - V
        n = np.stack([e[:, 1], -e[:, 0]], 1) / np.hypot(e[:, 0], e[:, 1])[:, None]
        out.append((n, (n * V).sum(1), V.min(0), V.max(0)))
    return out


def first_hit(y, prisms, p, h):
    """ray parameter mu of the first hit (1 = ground) for bearings y (n,2), phi* = 0"""
    d = h * y
    best = np.ones(len(y))
    for (N, c, _, _), H in prisms:
        lo = np.zeros(len(y)); hi = np.full(len(y), np.inf)
        for n, ci in zip(N, c):
            num = ci - n @ p; den = d @ n
            with np.errstate(divide="ignore", invalid="ignore"):
                t = num / den
            hi = np.where(den > 0, np.minimum(hi, t), hi)
            lo = np.where(den < 0, np.maximum(lo, t), lo)
            hi = np.where((den == 0) & (num < 0), -1.0, hi)
        mu = np.maximum(lo, 1 - H / h)
        hit = (mu <= np.minimum(hi, 1.0)) & (lo <= hi)
        best = np.where(hit & (mu < best), mu, best)
    return best


def depth(x, F):
    """distance to the boundary for points of K, negative outside"""
    out = np.full(len(x), -np.inf)
    for N, c, lo, hi in F:
        i = np.flatnonzero((x[:, 0] >= lo[0]) & (x[:, 0] <= hi[0]) & (x[:, 1] >= lo[1]) & (x[:, 1] <= hi[1]))
        if len(i):
            out[i] = np.maximum(out[i], (c - x[i] @ N.T).min(1))
    return out


def scan(prisms, p, h, dalpha_deg, drho, tilt_deg=0.0, seed=0):
    """accepted bearings, h~, margins d(y), weight dy^2"""
    rng = np.random.default_rng(seed)
    dy = np.tan(np.deg2rad(dalpha_deg))
    g = np.arange(-R, R + dy / 2, dy)
    Y1, Y2 = np.meshgrid(g, g)
    y = np.stack([Y1.ravel(), Y2.ravel()], 1)
    y = y[(y**2).sum(1) < R**2]
    s = np.sqrt(1 + (y**2).sum(1))
    yt, eps = y, 0.0
    if tilt_deg > 0:                      # rotation by the tilt about a horizontal axis
        al = np.deg2rad(tilt_deg); u = rng.uniform(0, 2 * np.pi)
        k = np.array([np.cos(u), np.sin(u), 0.0])
        v = np.c_[y, -np.ones(len(y))]
        v = v * np.cos(al) + np.cross(k, v) * np.sin(al) + np.outer(v @ k, k) * (1 - np.cos(al))
        yt = v[:, :2] / -v[:, 2:]
        eps = np.tan(FOV_HALF + al) - R   # bound of |y' - y| on D
        assert np.hypot(*(yt - y).T).max() <= eps
    st = np.sqrt(1 + (yt**2).sum(1))
    rho = first_hit(yt, prisms, p, h) * h * st
    if drho > 0:
        rho = rho + rng.uniform(-drho, drho, len(y))
    h_t = (rho / s).max()
    # |rho~/s - h| <= drho + h eps, hence the bound delta_h (h <= (h~ + drho)/(1 - eps))
    hbar = (h_t + drho) / (1 - eps)
    delta_h = drho + hbar * eps
    tau0 = max(drho + delta_h * S_D + hbar * eps, 1e-9)
    ok = np.abs(rho - h_t * s) <= tau0
    d = (tau0 + drho + hbar * eps) * np.sqrt((y**2).sum(1)) / s + hbar * eps
    return y[ok], h_t, d[ok], dy**2


def ground_points(yg, h_t, p, z):
    a, b, c = z
    Rm = np.array([[np.cos(c), -np.sin(c)], [np.sin(c), np.cos(c)]])
    return p + np.array([a, b]) + h_t * yg @ Rm.T


def bnb(yg, h_t, d, F, p, a0=2.0, b0=np.deg2rad(1.0), levels=7, box_c=BOX_C, verbose=True):
    """poses z are relative to z*; returns the per-level statistics and the kept centres"""
    q = np.random.default_rng(1).permutation(len(yg))
    yg, d = yg[q], d[q]
    r = np.sqrt((yg**2).sum(1))
    parts = [slice(0, 1000), slice(1000, 6000), slice(6000, None)]   # stop at the first return found
    n1 = int(round(BOX_P / a0)); n3 = int(round(BOX_PHI / b0))
    c1 = (np.arange(n1) - (n1 - 1) / 2) * 2 * a0
    c3 = (np.arange(n3) - (n3 - 1) / 2) * 2 * b0
    cells = np.array([(x, y, w) for x in c1 for y in c1 for w in c3]) + box_c
    a, b, stats = a0, b0, []
    for lev in range(levels):
        m = d + np.sqrt(2) * a + 2 * h_t * r * np.sin(b / 2)
        kept = np.array([not any((depth(ground_points(yg[q], h_t, p, zc), F) > m[q]).any()
                                 for q in parts) for zc in cells])
        keep = cells[kept]
        inside = bool(np.any(np.all(np.abs(keep) <= np.array([a, a, b]) + 1e-12, axis=1)))
        far = np.sqrt((np.abs(keep[:, 0]) + a)**2 + (np.abs(keep[:, 1]) + a)**2
                      + (ELL * (np.abs(keep[:, 2]) + b))**2).max()
        stats.append((lev, a, np.rad2deg(b), len(cells), len(keep), inside, far))
        if verbose:
            print(f" {lev:2d}  {a:.4f}  {np.rad2deg(b):.4f}  {len(cells):6d} "
                  f"{len(keep):6d}  {inside!s:5s}  {far:8.3f}", flush=True)
        a, b = a / 2, b / 2
        sh = np.array([(sx * a, sy * a, sw * b) for sx in (-1, 1)
                       for sy in (-1, 1) for sw in (-1, 1)])
        cells = (keep[:, None, :] + sh[None, :, :]).reshape(-1, 3)
    return stats, keep


FOOT = halfplanes([b for b, _ in BLOCKS])
PRISMS = list(zip(halfplanes([b for b, _ in BLOCKS + UNMAPPED]), [H for _, H in BLOCKS + UNMAPPED]))
# (range noise [m], tilt error [deg])
CASES = [(0.0, 0.0), (0.05, 0.0), (0.2, 0.0), (0.05, 0.1)]


def gamma_and_c(yg, h_t, wt, m, r):
    """on a grid of the ball |z|_ell <= r: gamma = max(J - J_m) and c = min J/|z|"""
    x0 = ground_points(yg, h_t, P_STAR, (0, 0, 0))
    use = np.zeros(len(yg), bool)
    for N, c, _, _ in FOOT:
        use |= (x0 @ N.T - c).max(1) <= 1.5 * R * H_STAR * r / ELL + r
    yg, m = yg[use], m[use]
    g = np.linspace(-r, r, 21)
    gam, c = 0.0, np.inf
    for a in g:
        for b in g:
            for w in g:
                n = np.sqrt(a * a + b * b + w * w)
                if 1e-9 < n <= r * (1 + 1e-9):
                    z = (a, b, w / ELL)
                    J = rigid(E, z).intersection(K).area / H_STAR**2
                    c = min(c, J / n)
                    gam = max(gam, J - wt * (depth(ground_points(yg, h_t, P_STAR, z), FOOT) > m).sum())
    return gam, c


if __name__ == "__main__":
    for dr, tilt in CASES:
        yg, h_t, d, wt = scan(PRISMS, P_STAR, H_STAR, 0.2, dr, tilt)
        dep = depth(ground_points(yg, h_t, P_STAR, (0, 0, 0)), FOOT)
        print(f"drho={dr} m, tilt={tilt} deg, d(y) median {np.median(d):.4f} max {d.max():.4f} m, accepted returns={len(yg)}, "
              f"h~-h*={h_t - H_STAR:+.3f}, J(z*)={wt * (dep > 0).sum():.3e}, largest depth at z*={max(dep.max(), 0):.3f}")
        print(" lev   a[m]   b[deg]   cells   kept  z* in  enclosure")
        st, keep = bnb(yg, h_t, d, FOOT, P_STAR)
        m = d + np.sqrt(2) * st[-1][1] + 2 * h_t * np.sqrt((yg**2).sum(1)) * np.sin(np.deg2rad(st[-1][2]) / 2)
        gam, c = gamma_and_c(yg, h_t, wt, m, st[-1][6])
        print(f" evaluations: {sum(x[3] for x in st)}; gamma={gam:.3e}, c={c:.3e}, "
              f"bound of Prop. 8.3(c) at the last level {gam / c:.3f}", flush=True)
    for dr, tilt in CASES[1:]:            # the certificate for independent noise samples
        bad = worst = 0
        for seed in range(100):
            yg, h_t, d, wt = scan(PRISMS, P_STAR, H_STAR, 0.2, dr, tilt, seed)
            q = depth(ground_points(yg, h_t, P_STAR, (0, 0, 0)), FOOT) / d
            bad += q.max() > 1; worst = max(worst, q.max())
        print(f"drho={dr}, tilt={tilt}: scans with a return deeper than d(y) at z*: {bad}/100, largest depth/d(y) {worst:.2f}", flush=True)
    # the same search without the false returns accepted at the wall bases
    yg, h_t, d, wt = scan(PRISMS, P_STAR, H_STAR, 0.2, 0.05)
    true = first_hit(yg, PRISMS, P_STAR, H_STAR) == 1
    st, _ = bnb(yg[true], h_t, d[true], FOOT, P_STAR, verbose=False)
    print(f"drho=0.05 without the {np.sum(~true)} false returns: enclosure at the last level {st[-1][6]:.3f}")
