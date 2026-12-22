"""Algorithm 1 on 40 random scenes (six convex buildings, eight unmapped boxes)."""
import numpy as np
from shapely import affinity
from shapely.geometry import LineString, MultiPoint, Point
from certify_bnb import ELL, H_STAR, R, bnb, ccw, halfplanes, scan

rng = np.random.default_rng(2026)
h, p = H_STAR, np.zeros(2)


def rpoly(c, r):
    a = np.sort(rng.uniform(0, 2 * np.pi, rng.integers(4, 7)))
    return MultiPoint([(c[0] + r * np.cos(t), c[1] + r * np.sin(t)) for t in a]).convex_hull


def shadow(q, H):
    l = h / (h - H)
    return q.union(affinity.scale(q, l, l, origin=(0, 0))).convex_hull


def margin(P, H, U):
    """c0 = min of sigma on |zeta|_ell = 1 (random search with refinement)"""
    sh = [shadow(q, x) for q, x in zip(P, H)] + [shadow(q, x) for q, x in U]
    disc = Point(0, 0).buffer(h * R, quad_segs=200)
    rows = []
    for j, q in enumerate(P):
        V = ccw(q)
        for a, b in zip(V, np.roll(V, -1, 0)):
            nu = np.array([(b - a)[1], -(b - a)[0]]) / np.hypot(*(b - a))
            if nu @ (p - a) <= 0:
                continue
            L = LineString([a, b]).intersection(disc)
            for i, o in enumerate(sh):
                if i != j:
                    L = L.difference(o)
            for g in getattr(L, "geoms", [L]):
                if g.length > 1e-6:
                    A, B = np.array(g.coords[0]), np.array(g.coords[-1])
                    m = max(4, int(g.length / 0.25)); t = (np.arange(m) + 0.5) / m
                    X = A + (B - A) * t[:, None]
                    rows.append(np.c_[np.tile(nu, (m, 1)), (nu[1] * X[:, 0] - nu[0] * X[:, 1]) / ELL,
                                      np.full(m, g.length / m)])
    G = np.vstack(rows)
    sig = lambda u: np.maximum(-(u @ G[:, :3].T), 0) @ G[:, 3] / h**2
    r2 = np.random.default_rng(5)
    u = r2.normal(size=(20000, 3)); u /= np.linalg.norm(u, axis=1)[:, None]
    v = sig(u); best, ub = v.min(), u[v.argmin()]
    for sc in (0.05, 0.02, 0.005, 0.001):
        w = ub + sc * r2.normal(size=(4000, 3)); w /= np.linalg.norm(w, axis=1)[:, None]
        v = sig(w)
        if v.min() < best:
            best, ub = v.min(), w[v.argmin()]
    return best


res = []
for k in range(40):
    P, H = [], []
    while len(P) < 6:
        q = rpoly(rng.uniform(-45, 45, 2), rng.uniform(6, 14))
        if q.area < 60 or any(q.distance(o) < 4 for o in P) or q.distance(Point(0, 0)) < 2:
            continue
        P.append(q); H.append(rng.uniform(8, 40))
    U = [(rpoly(rng.uniform(-45, 45, 2), rng.uniform(0.5, 2)), rng.uniform(0.5, 4)) for _ in range(8)]
    F = halfplanes(P)
    prisms = list(zip(F, H)) + list(zip(halfplanes([q for q, _ in U]), [x for _, x in U]))
    yg, h_t, d, wt = scan(prisms, p, h, 0.4, 0.05, seed=k)
    st, keep = bnb(yg, h_t, d, F, p, verbose=False)
    res.append((margin(P, H, U), all(x[5] for x in st), st[-1][6], sum(x[3] for x in st)))
    print(f"{k:2d}  c0={res[-1][0]:.2e}  z* in {res[-1][1]}  R={res[-1][2]:.3f}  evaluations={res[-1][3]}", flush=True)
r = np.array([[a, c, e] for a, _, c, e in res])
print(f"true pose kept in {sum(b for _, b, _, _ in res)}/40 scenes; R: median {np.median(r[:, 1]):.3f}, "
      f"quartiles {np.percentile(r[:, 1], 25):.3f} {np.percentile(r[:, 1], 75):.3f}, max {r[:, 1].max():.3f}; "
      f"evaluations: median {np.median(r[:, 2]):.0f}, max {r[:, 2].max():.0f}; "
      f"rank correlation of R and c0: {np.corrcoef(r[:, 0].argsort().argsort(), r[:, 1].argsort().argsort())[0, 1]:.2f}")
