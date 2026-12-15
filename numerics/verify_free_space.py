"""
Numerical checks for the free-space functional J and the two-sided misfit Phi.

Scene: prism buildings K_j (convex polygons) with heights H_j, flat ground,
UAV at s* = (p*, h*), yaw phi* = 0, nadir field of view of half-angle 35 deg.
All lengths in metres.  The weight is w = 1 on the bearing plane, so that
J(z) = h^{-2} |T_z(E) cap K| with E the visible ground at the true pose.

Every number quoted in the paper is printed by this script.
"""
import numpy as np
import shapely
from shapely.geometry import Polygon, Point, box, LineString, MultiLineString
from shapely.ops import unary_union
from shapely import affinity
from scipy.optimize import minimize

np.set_printoptions(precision=5, suppress=True)
RES = 256                       # resolution of the field-of-view disc

# ---------------------------------------------------------------- scene ----
H_STAR = 80.0
P_STAR = np.array([3.0, -2.0])
FOV_HALF = np.deg2rad(35.0)
R_FOV = H_STAR * np.tan(FOV_HALF)

BLOCKS = [  # (footprint polygon, height)
    (Polygon([(14, 6), (34, 6), (34, 22), (14, 22)]), 30.0),
    (Polygon([(-30, 4), (-12, 4), (-12, 26), (-30, 26)]), 18.0),
    (Polygon([(-28, -30), (-8, -30), (-8, -14), (-28, -14)]), 24.0),
    (Polygon([(10, -34), (30, -34), (30, -16), (18, -12), (10, -16)]), 12.0),
    (Polygon([(-4, 24), (8, 24), (8, 40), (-4, 40)]), 40.0),
]
UNMAPPED = [(box(-6, -12, -2, -10), 2.0)]      # a parked van, not on the map

K = unary_union([b for b, _ in BLOCKS])


def homothety(geom, centre, t):
    return affinity.scale(geom, xfact=t, yfact=t, origin=(centre[0], centre[1]))


def shadow(block, height, p, h):
    """Invisible ground of one convex prism: conv(K_j u lambda_j K_j)."""
    lam = h / (h - height)
    return block.union(homothety(block, p, lam)).convex_hull


def fov(p, h):
    return Point(p[0], p[1]).buffer(h * np.tan(FOV_HALF), resolution=RES)


def visible_ground(p, h, heights, with_unmapped=True, window=None):
    occl = [shadow(b, H, p, h) for (b, _), H in zip(BLOCKS, heights)]
    if with_unmapped:
        occl += [shadow(b, H, p, h) for b, H in UNMAPPED]
    win = fov(p, h) if window is None else window
    return win.difference(unary_union(occl))


H_TRUE = np.array([H for _, H in BLOCKS])
E = visible_ground(P_STAR, H_STAR, H_TRUE)      # observed ground, world frame


def rigid(geom, zeta):
    """T_zeta = S_{z*+zeta} o S_{z*}^{-1}, h fixed: rotate about p*, translate."""
    dpx, dpy, dphi = zeta
    g = affinity.rotate(geom, dphi, origin=(P_STAR[0], P_STAR[1]), use_radians=True)
    return affinity.translate(g, dpx, dpy)


def J(zeta, Eset=E):
    return rigid(Eset, zeta).intersection(K).area / H_STAR**2


# ------------------------------------------------------- contact set Gamma ----
def contact_samples(Eset, n_per_m=50):
    """Sample points, outward normals of K and arclength weights on Gamma."""
    gam = Eset.boundary.intersection(K.boundary)
    lines = []
    if isinstance(gam, LineString):
        lines = [gam]
    elif hasattr(gam, "geoms"):
        for g in gam.geoms:
            if isinstance(g, LineString):
                lines.append(g)
            elif isinstance(g, MultiLineString):
                lines.extend(g.geoms)
    pts, nrm, wts = [], [], []
    for ln in lines:
        c = np.asarray(ln.coords)
        for a, b in zip(c[:-1], c[1:]):
            L = np.linalg.norm(b - a)
            if L < 1e-9:
                continue
            tvec = (b - a) / L
            nvec = np.array([-tvec[1], tvec[0]])
            mid = 0.5 * (a + b)
            if K.contains(Point(*(mid + 1e-4 * nvec))):   # make n point out of K
                nvec = -nvec
            m = max(2, int(np.ceil(L * n_per_m)))
            s = (np.arange(m) + 0.5) / m
            for si in s:
                pts.append(a + si * (b - a))
                nrm.append(nvec)
                wts.append(L / m)
    return np.array(pts), np.array(nrm), np.array(wts), sum(l.length for l in lines)


GP, GN, GW, GLEN = contact_samples(E)


def V(zeta, x):
    dpx, dpy, dphi = zeta
    d = x - P_STAR
    return np.array([dpx, dpy]) + dphi * np.stack([-d[:, 1], d[:, 0]], axis=1)


def sigma(zeta, P=GP, N=GN, W=GW):
    vn = np.sum(N * V(zeta, P), axis=1)
    return np.sum(W * np.maximum(-vn, 0.0)) / H_STAR**2


ELL = 10.0   # length scale in the norm |zeta|^2 = |dp|^2 + (ELL dphi)^2


def unit(zeta):
    z = np.asarray(zeta, float)
    return z / np.sqrt(z[0]**2 + z[1]**2 + (ELL * z[2])**2)


def margin(P=GP, N=GN, W=GW, n=4000, seed=0):
    rng = np.random.default_rng(seed)
    best = (np.inf, None)
    for _ in range(n):
        u = rng.normal(size=3)
        u = u / np.linalg.norm(u)
        zeta = np.array([u[0], u[1], u[2] / ELL])
        val = sigma(zeta, P, N, W)
        if val < best[0]:
            best = (val, zeta)

    def f(v):
        v = v / np.linalg.norm(v)
        return sigma(np.array([v[0], v[1], v[2] / ELL]), P, N, W)
    z0 = best[1].copy(); z0[2] *= ELL
    res = minimize(f, z0, method="Nelder-Mead", options=dict(xatol=1e-10, fatol=1e-14, maxiter=4000))
    v = res.x / np.linalg.norm(res.x)
    return res.fun, np.array([v[0], v[1], v[2] / ELL])


def section(title):
    print("\n" + "=" * 72 + "\n" + title + "\n" + "=" * 72)


# ------------------------------------------------- 1. scene statistics ----
section("1. Scene")
print(f"h* = {H_STAR}, p* = {P_STAR}, FOV ground radius = {R_FOV:.3f} m")
print(f"area of observed ground E = {E.area:.3f} m^2")
print(f"J(z*) = {J((0, 0, 0)):.3e}")
print(f"length of contact set Gamma = {GLEN:.3f} m")

# ------------------------------------------- 2. first-order expansion ----
section("2. First-order expansion  J(z*+t zeta)/t  ->  sigma(zeta)")
dirs = {
    "dp = (1,0)": (1.0, 0.0, 0.0),
    "dp = (0,1)": (0.0, 1.0, 0.0),
    "dp = (-1,-1)/sqrt2": (-1 / np.sqrt(2), -1 / np.sqrt(2), 0.0),
    "dphi = 1/ELL": (0.0, 0.0, 1.0 / ELL),
    "mixed (0.6,-0.8,0.5/ELL)": unit((0.6, -0.8, 0.5 / ELL)),
}
print(f"{'direction':28s} {'t=1e-1':>11s} {'t=1e-2':>11s} {'t=1e-3':>11s} {'sigma':>11s}")
for name, zeta in dirs.items():
    zeta = np.asarray(zeta, float)
    row = [J(t * zeta) / t for t in (1e-1, 1e-2, 1e-3)]
    print(f"{name:28s} " + " ".join(f"{v:11.6f}" for v in row) + f" {sigma(zeta):11.6f}")

c0, zmin = margin()
section("3. Contact margin c0 = min_{|zeta|=1} sigma(zeta)")
print(f"c0 = {c0:.6f}, attained near zeta = {zmin} (dphi in rad)")

# --------------------------------------------------- 4. street canyon ----
section("4. Street canyon: a flat direction")
canyon_K = unary_union([box(-100, 8, 100, 60), box(-100, -60, 100, -8)])
canyon_E = Point(0, 0).buffer(R_FOV, resolution=RES).difference(canyon_K)
for t in (0.5, 1.0, 2.0):
    Ec = affinity.translate(canyon_E, t, 0)
    Ef = affinity.translate(canyon_E, 0, t)
    print(f"t = {t:4.1f}:  J along street = {Ec.intersection(canyon_K).area / H_STAR**2:.3e}"
          f",  J across street = {Ef.intersection(canyon_K).area / H_STAR**2:.6f}")

# ------------------------------------------- 5. altitude blindness ----
section("5. Altitude: J(p*, h*-t, phi*) vanishes for t <= min_j H_j")
Hmin = H_TRUE.min()
print(f"min_j H_j = {Hmin}")
for t in (0.0, 4.0, 8.0, 11.0, 12.0, 12.5, 14.0, 18.0):
    Eh = homothety(E, P_STAR, (H_STAR - t) / H_STAR)
    Jh = Eh.intersection(K).area / (H_STAR - t)**2
    print(f"t = {t:5.1f}:  J = {Jh:.6e}")
for t in (0.5, 1.0, 2.0):
    Eh = homothety(E, P_STAR, (H_STAR + t) / H_STAR)
    Jh = Eh.intersection(K).area / (H_STAR + t)**2
    print(f"t = -{t:4.1f} (higher):  J = {Jh:.6e}")
# Zeros far below h*: J(p*,h,phi*) = h*^{-2} |E cap Z_{p*,h*/h}(K)| vanishes
# again once the scaled footprints have left the observed region.
dK = K.distance(Point(*P_STAR))
print(f"dist(p*,K) = {dK:.3f},  bound dist(p*,K)/tan(35 deg) = {dK / np.tan(FOV_HALF):.3f}")


def J_alt(h):
    return E.intersection(homothety(K, P_STAR, H_STAR / h)).area / H_STAR**2


lo, hi = 1.0, H_STAR - Hmin - 1.0          # J(lo) = 0 < J(hi)
for _ in range(60):
    mid = 0.5 * (lo + hi)
    if J_alt(mid) > 1e-12:
        hi = mid
    else:
        lo = mid
print(f"largest h below h*-Hmin with J = 0: {lo:.3f}")
for h in (10.0, 19.0, 21.5, 22.0, 30.0, 45.0, 60.0):
    print(f"h = {h:5.1f}:  J = {J_alt(h):.6e}")

# ------------------------------------------- 6. stability under noise ----
section("6. Stability: minimiser of perturbed J versus the bound 2 eta / c0")
# False ground returns in a strip of width d just inside the facing wall x = 14
# of block 0 (the effect of a footprint drawn too far into the street, or of
# range noise at the wall base).


def perturbed_E(d):
    strip = box(14.0, 6.0, 14.0 + d, 22.0).intersection(fov(P_STAR, H_STAR))
    return E.union(strip), strip.area


grid_p = np.linspace(-0.6, 0.6, 49)
grid_f = np.deg2rad(np.linspace(-0.5, 0.5, 21))
ball_ratio = np.inf
for dx in grid_p[::4]:
    for dy in grid_p[::4]:
        for df in grid_f[::2]:
            z = np.array([dx, dy, df])
            nz = np.sqrt(dx**2 + dy**2 + (ELL * df)**2)
            if nz > 1e-9:
                ball_ratio = min(ball_ratio, J(z) / nz)
print(f"c_ball = min J(z)/|z - z*| over the search box = {ball_ratio:.6f}")
print(f"{'d [m]':>6s} {'eta':>11s} {'minimiser (dx,dy,dphi_deg)':>30s} {'|err|':>8s} {'2eta/c0':>12s}")
for d in (0.1, 0.2, 0.4):
    Et, a = perturbed_E(d)
    best, zbest = np.inf, None
    for dx in grid_p:
        for dy in grid_p:
            for df in grid_f:
                v = rigid(Et, (dx, dy, df)).intersection(K).area / H_STAR**2
                if v < best - 1e-15:
                    best, zbest = v, np.array([dx, dy, df])
    err = np.sqrt(zbest[0]**2 + zbest[1]**2 + (ELL * zbest[2])**2)
    eta = a / H_STAR**2
    zs = f"({zbest[0]:+.3f},{zbest[1]:+.3f},{np.rad2deg(zbest[2]):+.3f})"
    print(f"{d:6.2f} {eta:11.3e} {zs:>30s} {err:8.4f} {2 * eta / c0:12.4f}")

print("altitude error: the observed ground is mapped with h*+dh instead of h*")
print(f"{'dh [m]':>7s} {'sup|J~-J|':>11s} {'minimiser (dx,dy,dphi_deg)':>30s} {'|err|':>8s} {'2 sup/c0':>13s}")
for dh in (0.25, 0.5, 1.0):
    Et = homothety(E, P_STAR, (H_STAR + dh) / H_STAR)
    best, zbest, sup = np.inf, None, 0.0
    for dx in grid_p:
        for dy in grid_p:
            for df in grid_f:
                v = rigid(Et, (dx, dy, df)).intersection(K).area / H_STAR**2
                if v < best - 1e-15:
                    best, zbest = v, np.array([dx, dy, df])
    for dx in grid_p[::4]:
        for dy in grid_p[::4]:
            for df in grid_f[::2]:
                z = (dx, dy, df)
                sup = max(sup, abs(rigid(Et, z).intersection(K).area - rigid(E, z).intersection(K).area) / H_STAR**2)
    err = np.sqrt(zbest[0]**2 + zbest[1]**2 + (ELL * zbest[2])**2)
    zs = f"({zbest[0]:+.3f},{zbest[1]:+.3f},{np.rad2deg(zbest[2]):+.3f})"
    print(f"{dh:7.2f} {sup:11.3e} {zs:>30s} {err:8.4f} {2 * sup / c0:13.4f}")

# ------------------------------------- 7. two-sided misfit and heights ----
section("7. Two-sided misfit Phi: V-shape in a building height")


def Phi(zeta, heights, Eset=E, with_unmapped_pred=False):
    pz = P_STAR + np.array(zeta[:2])
    obs = rigid(Eset, zeta)
    # the predicted window is the image of the same field of view, S_z(D)
    pred = visible_ground(pz, H_STAR, heights, with_unmapped=with_unmapped_pred,
                          window=rigid(fov(P_STAR, H_STAR), zeta))
    return obs.symmetric_difference(pred).area / H_STAR**2


def front_speed(j, heights):
    """Predicted d Phi / d H_j = h^-2 int_{front_j} |n.(a-p)|/(h-H_j)."""
    b, _ = BLOCKS[j]
    Hj = heights[j]
    sh = shadow(b, Hj, P_STAR, H_STAR)
    front = E.boundary.intersection(sh.boundary).difference(b.boundary.buffer(1e-6))
    lines = []
    if isinstance(front, LineString):
        lines = [front]
    elif hasattr(front, "geoms"):
        for g in front.geoms:
            if isinstance(g, LineString):
                lines.append(g)
            elif isinstance(g, MultiLineString):
                lines.extend(g.geoms)
    tot = 0.0
    for ln in lines:
        c = np.asarray(ln.coords)
        for a0, a1 in zip(c[:-1], c[1:]):
            L = np.linalg.norm(a1 - a0)
            if L < 1e-9:
                continue
            tv = (a1 - a0) / L
            nv = np.array([-tv[1], tv[0]])
            m = 50
            s = (np.arange(m) + 0.5) / m
            for si in s:
                a = a0 + si * (a1 - a0)
                tot += abs(nv @ (a - P_STAR)) / (H_STAR - Hj) * L / m
    return tot / H_STAR**2


heights_true = H_TRUE.copy()
print("with no unmapped object in the data (observed = visible ground of mapped scene):")
E_mapped = visible_ground(P_STAR, H_STAR, H_TRUE, with_unmapped=False)
for j in (0, 3):
    slope = front_speed(j, heights_true)
    vals = []
    for eta in (-1.0, -0.1, 0.1, 1.0):
        Hp = heights_true.copy(); Hp[j] += eta
        vals.append(Phi((0, 0, 0), Hp, Eset=E_mapped) / abs(eta))
    print(f"block {j} (H={heights_true[j]}): Phi/|eta| at eta=-1,-0.1,0.1,1: "
          + " ".join(f"{v:.6f}" for v in vals) + f"   predicted slope {slope:.6f}")
print(f"Phi(z*,H*) without unmapped object  = {Phi((0, 0, 0), heights_true, Eset=E_mapped):.3e}")
print(f"Phi(z*,H*) with the parked van      = {Phi((0, 0, 0), heights_true):.6f}"
      f"   (= h^-2 x hidden area {(E_mapped.area - E.area):.3f} m^2)")

# ------------------------------- 8. two-sided misfit: pose expansion ----
section("8. Two-sided misfit: Phi(z*+t zeta, H*)/t -> int |n . (t(x) dp + dphi J(x-p))|")


def boundary_samples(Eset, per_m=40):
    """Samples of the relative boundary of Eset (FOV circle removed), with the
    outward normal of Eset and the shadow parameter t(x)."""
    circ = fov(P_STAR, H_STAR).boundary.buffer(1e-6)
    bd = Eset.boundary.difference(circ)
    lines = []
    for g in getattr(bd, "geoms", [bd]):
        if isinstance(g, LineString):
            lines.append(g)
        elif isinstance(g, MultiLineString):
            lines.extend(g.geoms)
    X, N, W, T = [], [], [], []
    for ln in lines:
        c = np.asarray(ln.coords)
        for a0, a1 in zip(c[:-1], c[1:]):
            L = np.linalg.norm(a1 - a0)
            if L < 1e-9:
                continue
            tv = (a1 - a0) / L
            nv = np.array([-tv[1], tv[0]])
            mid = 0.5 * (a0 + a1)
            if not Eset.contains(Point(*(mid - 1e-4 * nv))):
                nv = -nv                       # nv points out of Eset
            m = max(2, int(np.ceil(L * per_m)))
            for si in (np.arange(m) + 0.5) / m:
                x = a0 + si * (a1 - a0)
                if K.boundary.distance(Point(*x)) < 1e-6:
                    tx = 1.0
                else:
                    seg = LineString([tuple(x), tuple(P_STAR)])
                    tx = None
                    for (b, _), Hb in zip(BLOCKS, H_TRUE):
                        if shadow(b, Hb, P_STAR, H_STAR).boundary.distance(Point(*x)) > 1e-6:
                            continue                   # x is not on this block's shadow boundary
                        inter = seg.intersection(b)
                        pts = shapely.get_coordinates(inter)
                        vtx = np.asarray(b.exterior.coords)
                        near = np.array([seg.distance(Point(*v)) < 1e-6 for v in vtx])
                        if near.any():                 # tangent ray through a corner
                            pts = np.vstack([pts.reshape(-1, 2), vtx[near]])
                        if len(pts) == 0:
                            continue
                        k = pts[np.argmax(np.linalg.norm(pts - P_STAR, axis=1))]
                        tx = np.linalg.norm(x - P_STAR) / np.linalg.norm(k - P_STAR)
                    if tx is None:
                        tx = 1.0
                X.append(x); N.append(nv); W.append(L / m); T.append(tx)
    return np.array(X), np.array(N), np.array(W), np.array(T)


BX, BN, BW, BT = boundary_samples(E_mapped)
print(f"relative boundary length = {BW.sum():.3f} m, max shadow parameter t(x) = {BT.max():.4f}")


def two_sided_slope(zeta):
    dpx, dpy, dphi = zeta
    d = BX - P_STAR
    W = BT[:, None] * np.array([dpx, dpy])[None, :] + dphi * np.stack([-d[:, 1], d[:, 0]], axis=1)
    return np.sum(BW * np.abs(np.sum(BN * W, axis=1))) / H_STAR**2


print(f"{'direction':28s} {'t=1e-1':>11s} {'t=1e-2':>11s} {'t=1e-3':>11s} {'formula':>11s} {'t(x)=1':>11s}")
for name, zeta in dirs.items():
    zeta = np.asarray(zeta, float)
    row = [Phi(t * zeta, heights_true, Eset=E_mapped) / t for t in (1e-1, 1e-2, 1e-3)]
    dpx, dpy, dphi = zeta
    d = BX - P_STAR
    W1 = np.array([dpx, dpy])[None, :] + dphi * np.stack([-d[:, 1], d[:, 0]], axis=1)
    naive = np.sum(BW * np.abs(np.sum(BN * W1, axis=1))) / H_STAR**2
    print(f"{name:28s} " + " ".join(f"{v:11.6f}" for v in row) + f" {two_sided_slope(zeta):11.6f} {naive:11.6f}")

# ------------------------- 9. exact recovery under the strip perturbation ----
section("9. Exact recovery: min_{|zeta|=1} sigma(zeta) + g'(z*; zeta) for the strip")
# g(z) = h^-2 |T_z(A) cap K|, A = [14, 14+d] x [6, 22] the strip of false returns
# inside block 0.  A leaves K through Gamma_A = the three sides of A lying on
# dK, so g'(z*; zeta) = -h^-2 int_{Gamma_A} (nu . V_zeta)_+ with nu the outward
# normal of K: (-1,0) on x = 14, (0,-1) on y = 6, (0,1) on y = 22.


def gprime_strip(zeta, d, m=4000):
    pieces = [  # (start, end, outward normal of K)
        ((14.0, 6.0), (14.0, 22.0), (-1.0, 0.0)),
        ((14.0, 6.0), (14.0 + d, 6.0), (0.0, -1.0)),
        ((14.0, 22.0), (14.0 + d, 22.0), (0.0, 1.0)),
    ]
    tot = 0.0
    for a, b, nu in pieces:
        a, b, nu = np.array(a), np.array(b), np.array(nu)
        L = np.linalg.norm(b - a)
        s_ = (np.arange(m) + 0.5) / m
        X = a[None, :] + s_[:, None] * (b - a)[None, :]
        vn = V(zeta, X) @ nu
        tot += np.sum(np.maximum(vn, 0.0)) * L / m
    return -tot / H_STAR**2


rng = np.random.default_rng(3)
U = rng.normal(size=(20000, 3)); U /= np.linalg.norm(U, axis=1)[:, None]
for d in (0.1, 0.2, 0.4):
    best = min(sigma(np.array([u[0], u[1], u[2] / ELL])) + gprime_strip(np.array([u[0], u[1], u[2] / ELL]), d, 400)
               for u in U[:6000])
    print(f"d = {d:.1f}: min over the unit sphere of sigma + g' = {best:.6f}")
