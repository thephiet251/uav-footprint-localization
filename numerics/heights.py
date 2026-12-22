"""Heights of the buildings from a noisy discrete scan (Table 6).

The pose is the mean of the centres kept by Algorithm 1.  With the pose fixed, the
discrete two-sided misfit Phi (number of bearings where the accepted returns and the
predicted visible ground differ) is minimised by coordinate descent over the five
heights, on a grid of step 0.05 m in [1, 70] m, from 20 m for every building."""
import numpy as np
from scene import BLOCKS, P_STAR, H_STAR
from certify_bnb import (CASES, ELL, FOOT, PRISMS, R, bnb, scan)

DALPHA = 0.2
GRID = np.arange(1.0, 70.0001, 0.05)


def bearings(dalpha_deg):
    dy = np.tan(np.deg2rad(dalpha_deg))
    g = np.arange(-R, R + dy / 2, dy)
    Y1, Y2 = np.meshgrid(g, g)
    y = np.stack([Y1.ravel(), Y2.ravel()], 1)
    return y[(y**2).sum(1) < R**2], dy


def thresholds(y, p, phi, h):
    """thr[j][i]: the ray y_i is blocked by the prism over K_j iff H_j >= thr"""
    c, s = np.cos(phi), np.sin(phi)
    d = h * y @ np.array([[c, -s], [s, c]]).T
    out = []
    for N, cc, _, _ in FOOT:
        lo = np.zeros(len(y)); hi = np.ones(len(y))
        for n, ci in zip(N, cc):
            num = ci - n @ p; den = d @ n
            with np.errstate(divide="ignore", invalid="ignore"):
                t = num / den
            hi = np.where(den > 0, np.minimum(hi, t), hi)
            lo = np.where(den < 0, np.maximum(lo, t), lo)
        out.append(np.where(lo <= hi, h * (1 - hi), np.inf))
    return out


for dr, tilt in CASES:
    yg, h_t, d, wt = scan(PRISMS, P_STAR, H_STAR, DALPHA, dr, tilt)
    y, dy = bearings(DALPHA)
    acc = set(map(tuple, np.round(2 * yg / dy).astype(int)))
    A = np.array([tuple(k) in acc for k in np.round(2 * y / dy).astype(int)])
    assert A.sum() == len(yg)
    z = bnb(yg, h_t, d, FOOT, P_STAR, verbose=False)[1].mean(0)
    thr = thresholds(y, P_STAR + z[:2], z[2], h_t)
    est = np.full(5, 20.0)
    for sweep in range(10):
        old = est.copy()
        for j in range(5):
            free = ~np.any([thr[i] <= est[i] for i in range(5) if i != j], axis=0)
            o = np.argsort(thr[j][free]); t = thr[j][free][o]; a = A[free][o]
            ca = np.r_[0, np.cumsum(a)]; cr = np.r_[0, np.cumsum(~a)]
            k = np.searchsorted(t, GRID, side="right")
            m = ca[k] + cr[-1] - cr[k]
            est[j] = GRID[np.flatnonzero(m == m.min())].mean()
        if np.allclose(est, old):
            break
    err = np.sqrt(z[0]**2 + z[1]**2 + (ELL * z[2])**2)
    print(f"drho={dr}, tilt={tilt}: pose error {err:.3f}, sweeps {sweep + 1}, heights",
          " ".join(f"{e:.2f}" for e in est), " errors", " ".join(f"{e - H:+.2f}" for e, (_, H) in zip(est, BLOCKS)), flush=True)
