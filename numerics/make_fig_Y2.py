"""Figure 2: the data set Y in the plane of bearings for two nearby positions,
the true one p* of Section 9 and p' = p* + (6, 0) m, same altitude and yaw.
Each bearing is coloured by what its ray meets first; dashed, the footprint
images (K - p)/h*.  In the right panel the thin black curve is the boundary of
Y at p*, for comparison."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
from matplotlib.patches import Patch
from matplotlib.lines import Line2D
from scene import BLOCKS, UNMAPPED, P_STAR, H_STAR, FOV_HALF

N = 1400
R = np.tan(FOV_HALF)
g = np.linspace(-R, R, N)
Y1, Y2 = np.meshgrid(g, g)
inD = Y1**2 + Y2**2 < R**2
SHIFT = np.array([6.0, 0.0])
P2 = P_STAR + SHIFT

prisms = [(np.array(b.exterior.coords)[:-1], H, j) for j, (b, H) in enumerate(BLOCKS)]
prisms += [(np.array(b.exterior.coords)[:-1], H, -1) for b, H in UNMAPPED]


def classify(p):
    d = np.stack([H_STAR * Y1, H_STAR * Y2], -1)
    best = np.full(Y1.shape, np.inf)
    kind = np.zeros(Y1.shape, int)              # 0 ground, 1 roof, 2 wall, 3 van
    for V, H, j in prisms:
        if np.sum(V[:, 0] * np.roll(V[:, 1], -1) - np.roll(V[:, 0], -1) * V[:, 1]) < 0:
            V = V[::-1]
        lo = np.zeros(Y1.shape); hi = np.full(Y1.shape, np.inf)
        for a, b in zip(V, np.roll(V, -1, 0)):
            e = b - a; n = np.array([e[1], -e[0]])
            num = n @ (a - p); den = d @ n
            with np.errstate(divide="ignore", invalid="ignore"):
                t = num / den
            hi = np.where(den > 0, np.minimum(hi, t), hi)
            lo = np.where(den < 0, np.maximum(lo, t), lo)
            hi = np.where((den == 0) & (num < 0), -1.0, hi)
        mu0 = 1 - H / H_STAR
        mu = np.maximum(lo, mu0)
        hit = (mu <= np.minimum(hi, 1.0)) & (lo <= hi)
        better = hit & (mu < best)
        best = np.where(better, mu, best)
        kind = np.where(better, 3 if j < 0 else np.where(lo >= mu0, 2, 1), kind)
    img = kind.astype(float)
    img[~inD] = np.nan
    return img


cmap = ListedColormap(["#cfe2f3", "#6e6e6e", "#c0392b", "#111111"])
th = np.linspace(0, 2 * np.pi, 400)
imgs = [classify(P_STAR), classify(P2)]
cell = (2 * R / (N - 1))**2
for k, im in enumerate(imgs):
    print(f"panel {k}: area of Y (bearing units) = {(im == 0).sum() * cell:.4f}")

fig, axes = plt.subplots(1, 2, figsize=(9.6, 5.3))
for ax, im, p, title in zip(axes, imgs, (P_STAR, P2),
                            (r"(a) $p^*=(3,-2)$ m", r"(b) $p'=p^*+(6,0)$ m")):
    ax.imshow(im, extent=[-R, R, -R, R], origin="lower", cmap=cmap, vmin=-0.5, vmax=3.5,
              interpolation="nearest")
    ax.plot(R * np.cos(th), R * np.sin(th), color="0.35", lw=0.8)
    for beta in (60, 70, 80):
        r = 1 / np.tan(np.deg2rad(beta))
        ax.plot(r * np.cos(th), r * np.sin(th), ls=":", color="0.45", lw=0.7)
        ax.text(-r + 0.008, 0.008, rf"$\beta={beta}^\circ$", fontsize=7, color="0.3",
                ha="left", va="bottom")
    for V, H, j in prisms:
        if j < 0:
            continue
        W = (np.vstack([V, V[:1]]) - p) / H_STAR
        ax.plot(W[:, 0], W[:, 1], ls="--", color="white", lw=0.9)
    ax.plot(0, 0, marker="*", color="k", ms=9)
    ax.set_xlabel(r"$y_1$"); ax.set_ylabel(r"$y_2$")
    ax.set_xlim(-0.75, 0.75); ax.set_ylim(-0.75, 0.75); ax.set_aspect("equal")
    ax.set_title(title, fontsize=10)
# panel (a): heights of the buildings and the contact set Gamma (visible wall bases)
from shapely.geometry import LineString, MultiLineString, GeometryCollection
from scene import E, K
for V, H, j in prisms:
    if j < 0:
        continue
    c = (V.mean(0) - P_STAR) / H_STAR
    axes[0].text(c[0], c[1], f"{H:.0f} m", color="white", fontsize=7.5, ha="center", va="center")
gam = E.boundary.intersection(K.boundary)
segs = [gam] if isinstance(gam, LineString) else [q for q in getattr(gam, "geoms", []) if isinstance(q, LineString)]
glen = 0.0
for q in segs:
    xy = (np.array(q.coords) - P_STAR) / H_STAR
    axes[0].plot(xy[:, 0], xy[:, 1], color="#f5b700", lw=2.0, solid_capstyle="butt")
    glen += q.length
print(f"length of Gamma = {glen:.1f} m")
# boundary of Y at p* over the right panel
axes[1].contour(g, g, (imgs[0] == 0).astype(float), levels=[0.5], colors="k", linewidths=0.6)
fig.legend(handles=[Patch(color="#cfe2f3", label=r"ground return ($Y$)"),
                    Patch(color="#6e6e6e", label="roof"),
                    Patch(color="#c0392b", label="wall"),
                    Patch(color="#111111", label="unmapped van"),
                    Line2D([], [], color="#f5b700", lw=2.0, label=r"contact set $\Gamma$ in (a)"),
                    Line2D([], [], ls="--", color="0.4", label=r"footprint image $(K-p)/h^*$"),
                    Line2D([], [], color="k", lw=0.6, label=r"boundary of $Y$ at $p^*$ in (b)")],
           loc="lower center", ncol=4, fontsize=7.5, frameon=False)
fig.tight_layout(rect=(0, 0.08, 1, 1))
fig.savefig("fig_Y2.pdf"); fig.savefig("fig_Y2.png", dpi=140)

# J(p', h*, phi*) exactly on polygons: area of the observed ground translated by
# p' - p*, inside the footprints, divided by h*^2 (Section 9, text before Fig. 2)
from shapely import affinity
Jp = affinity.translate(E, *SHIFT).intersection(K).area
print(f"J(p', h*, phi*) = {Jp / H_STAR**2:.4e}  ({Jp:.1f} m^2 of observed ground)")
