"""Certified branch and bound for the pose (Algorithm 1 and Table 5).

Data: the discrete scans of verify_scan.py (rays on a square grid of bearings,
noise uniform in [-drho, drho], measured altitude h~, ground classification with
the tolerance tau0 = drho (1 + sqrt(1 + R_D^2))).
The footprints are eroded by d = (tau0 + drho) R_D / sqrt(1 + R_D^2) (Lemma 8.1):
    K_d = {x in K : dist(x, dK) >= d},
so that no accepted return lies in K_d at the true pose.  A cell with centre z_c
and half-widths (a, a, b) is discarded when
    J(z_c) = dy^2 #{y : S(y) in K_d}  >  Lambda(z_c) = dy^2 #{y : dist(S(y), dK_d) <= delta},
    delta = sqrt(2) a + 2 h~ R_D sin(b/2).
No threshold and no constant that depends on the unknown pose is used.
Errors are measured in |z|_ell^2 = |dp|^2 + ell^2 dphi^2, ell = 10 m."""
import sys
import numpy as np
import shapely
from scene import BLOCKS, UNMAPPED, P_STAR, H_STAR, FOV_HALF, E, rigid, K

ELL = 10.0
R = np.tan(FOV_HALF)


def ccw(poly):
    V = np.array(poly.exterior.coords)[:-1]
    s = np.sum(V[:, 0] * np.roll(V[:, 1], -1) - np.roll(V[:, 0], -1) * V[:, 1])
    return V if s > 0 else V[::-1]


PRISMS = [(ccw(b), H) for b, H in BLOCKS + UNMAPPED]


def eroded(d):
    """vertices of the polygons {x in K_j : dist(x, dK_j) >= d}"""
    out = []
    for b, _ in BLOCKS:
        g = b if d == 0 else b.buffer(-d, join_style="mitre", mitre_limit=1e6)
        if not g.is_empty:
            out.append(ccw(g))
    return out


def first_hit(y):
    """ray parameter mu of the first hit (1 = ground) for bearings y (n,2), phi* = 0"""
    d = H_STAR * y
    best = np.ones(len(y))
    for V, H in PRISMS:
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


def erosion_depth(drho):
    tau0 = drho * (1 + np.sqrt(1 + R**2))
    return tau0, (tau0 + drho) * R / np.sqrt(1 + R**2)


_cache = {}


def scan(dalpha_deg, drho, seed=0):
    """accepted returns (bearings), measured altitude h~, weight dy^2"""
    dy = np.tan(np.deg2rad(dalpha_deg))
    if dalpha_deg not in _cache:
        g = np.arange(-R, R + dy / 2, dy)
        Y1, Y2 = np.meshgrid(g, g)
        y = np.stack([Y1.ravel(), Y2.ravel()], 1)
        y = y[(y**2).sum(1) < R**2]
        s = np.sqrt(1 + (y**2).sum(1))
        _cache[dalpha_deg] = (y, s, first_hit(y) * H_STAR * s)
    y, s, rho = _cache[dalpha_deg]
    if drho > 0:
        rho = rho + np.random.default_rng(seed).uniform(-drho, drho, len(y))
    h_t = (rho / s).max()
    ground = np.abs(rho - h_t * s) <= max(erosion_depth(drho)[0], 1e-9)
    return y[ground], h_t, dy**2


def ground_points(yg, h_t, z):
    a, b, c = z
    Rm = np.array([[np.cos(c), -np.sin(c)], [np.sin(c), np.cos(c)]])
    return P_STAR + np.array([a, b]) + h_t * yg @ Rm.T


def in_set(x, F):
    inside = np.zeros(len(x), bool)
    for V in F:
        ok = np.ones(len(x), bool)
        for a, b in zip(V, np.roll(V, -1, 0)):
            e = b - a
            ok &= (e[0] * (x[:, 1] - a[1]) - e[1] * (x[:, 0] - a[0])) >= 0
        inside |= ok
    return inside


def near_boundary(x, F, delta):
    """dist(x, dF) <= delta"""
    out = np.zeros(len(x), bool)
    for V in F:
        c, r = V.mean(0), 0.0
        r = np.hypot(*(V - c).T).max() + delta
        idx = np.flatnonzero(((x - c)**2).sum(1) <= r * r)
        X = x[idx]; m = np.zeros(len(idx), bool)
        for a, b in zip(V, np.roll(V, -1, 0)):
            e = b - a; w = X - a
            t = np.clip((w @ e) / (e @ e), 0.0, 1.0)
            q = w - t[:, None] * e
            m |= (q * q).sum(1) <= delta * delta
        out[idx] |= m
    return out


def bnb(yg, h_t, wt, F, box_p=4.0, box_phi=np.deg2rad(2.0),
        a0=0.5, b0=np.deg2rad(0.25), levels=5):
    """z = (dp1, dp2, dphi) relative to z*; returns per-level statistics"""
    delta0 = np.sqrt(2) * a0 + 2 * h_t * R * np.sin(b0 / 2)
    dZ = np.sqrt(2) * box_p + 2 * h_t * R * np.sin(box_phi / 2)
    x0 = ground_points(yg, h_t, (0, 0, 0))
    use = in_set(x0, F) | near_boundary(x0, F, dZ + delta0)
    yg = yg[use]
    n1 = int(round(box_p / a0)); n3 = int(round(box_phi / b0))
    c1 = (np.arange(2 * n1) - n1 + 0.5) * 2 * a0
    c3 = (np.arange(2 * n3) - n3 + 0.5) * 2 * b0
    cells = np.array([(x, y, w) for x in c1 for y in c1 for w in c3])
    a, b, stats = a0, b0, []
    for lev in range(levels):
        delta = np.sqrt(2) * a + 2 * h_t * R * np.sin(b / 2)
        J = np.empty(len(cells)); Lam = np.empty(len(cells))
        for i, zc in enumerate(cells):
            x = ground_points(yg, h_t, zc)
            J[i] = in_set(x, F).sum()
            Lam[i] = near_boundary(x, F, delta).sum()
        kept = J <= Lam
        keep = cells[kept]
        inside = np.any(np.all(np.abs(keep) <= np.array([a, a, b]) + 1e-12, axis=1))
        far = np.sqrt((np.abs(keep[:, 0]) + a)**2 + (np.abs(keep[:, 1]) + a)**2
                      + (ELL * (np.abs(keep[:, 2]) + b))**2).max()
        stats.append((lev, a, np.rad2deg(b), delta, len(cells), len(keep), bool(inside), far, wt * Lam[kept].max()))
        print(f" {lev:2d}  {a:.4f}  {np.rad2deg(b):.4f}   {delta:.4f}  {len(cells):6d} "
              f"{len(keep):6d}  {inside!s:5s}  {far:8.3f}   {wt * Lam[kept].max():.3e}", flush=True)
        a, b = a / 2, b / 2
        sh = np.array([(sx * a, sy * a, sw * b) for sx in (-1, 1)
                       for sy in (-1, 1) for sw in (-1, 1)])
        cells = (keep[:, None, :] + sh[None, :, :]).reshape(-1, 3)
    return stats, len(yg)


def gamma_and_c(da, dr, r):
    """on a grid of the ball |z|_ell <= r: gamma = max(J - J_Kd) and c = min J/|z|"""
    F = eroded(erosion_depth(dr)[1])
    yg, h_t, wt = scan(da, dr)
    x0 = ground_points(yg, h_t, (0, 0, 0))
    yg = yg[in_set(x0, F) | near_boundary(x0, F, 1.5 * R * r * H_STAR / ELL + r)]
    g = np.linspace(-r, r, 21)
    gam, c = 0.0, np.inf
    for a in g:
        for b in g:
            for w in g:
                n = np.sqrt(a * a + b * b + w * w)
                if 0 < n <= r * (1 + 1e-9):
                    z = (a, b, w / ELL)
                    J = rigid(E, z).intersection(K).area / H_STAR**2
                    c = min(c, J / n)
                    gam = max(gam, J - wt * in_set(ground_points(yg, h_t, z), F).sum())
    return gam, c


def run(da, dr):
    d = erosion_depth(dr)[1]
    F = eroded(d)
    yg, h_t, wt = scan(da, dr)
    print(f"dalpha={da} deg, drho={dr} m, d={d:.4f} m, accepted returns={len(yg)}, "
          f"h~-h*={h_t - H_STAR:+.3f}, J_K(z*)={wt * in_set(ground_points(yg, h_t, (0, 0, 0)), [ccw(b) for b, _ in BLOCKS]).sum():.3e}, "
          f"J_Kd(z*)={wt * in_set(ground_points(yg, h_t, (0, 0, 0)), F).sum():.3e}")
    print(" lev   a[m]   b[deg]   delta[m]  cells   kept  z* in  enclosure  max Lambda")
    st, nuse = bnb(yg, h_t, wt, F)
    print(f" rays used: {nuse}, evaluations: {sum(s[4] for s in st)}")
    gam, c = gamma_and_c(da, dr, st[-1][7])
    print(f" ball |z|_ell <= {st[-1][7]:.3f}: gamma={gam:.3e}, c={c:.3e}, gamma/c={gam / c:.3f}, "
          f"bound of Prop. 8.3(b) at the last level {(gam + st[-1][8]) / c:.3f}", flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 3:
        run(float(sys.argv[1]), float(sys.argv[2]))
    else:
        for da, dr in [(0.2, 0.0), (0.2, 0.05), (0.2, 0.2)]:
            run(da, dr)
        # the certificate on independent noise samples: J_Kd(z*) = 0 in each scan
        for dr in (0.05, 0.2):
            F = eroded(erosion_depth(dr)[1]); FK = [ccw(b) for b, _ in BLOCKS]
            bad, low = 0, np.inf
            for seed in range(100):
                yg, h_t, wt = scan(0.2, dr, seed)
                x = ground_points(yg, h_t, (0, 0, 0))
                bad += in_set(x, F).any(); low = min(low, wt * in_set(x, FK).sum())
            print(f"drho={dr}: scans with J_Kd(z*)>0: {bad}/100, min J_K(z*)={low:.3e}")
