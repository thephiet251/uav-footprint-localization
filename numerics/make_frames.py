"""Figure: map frame, sensor frame, yaw, roll, pitch, a ray and its ground point."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Arc
from mpl_toolkits.mplot3d import proj3d

plt.rcParams.update({"font.family": "serif", "mathtext.fontset": "cm", "font.size": 15})
FS, FSS = 17, 13                            # label sizes: symbols, words

phi = np.deg2rad(30.0)                      # yaw
R = np.array([[np.cos(phi), -np.sin(phi)], [np.sin(phi), np.cos(phi)]])
p = np.array([2.2, 1.4]); h = 4.0          # UAV position and altitude
y = np.array([0.55, 0.20])                 # bearing in the sensor frame
Ry = R @ y
x = p + h * Ry                             # ground point S_z(y)
BLUE, RED, GREEN, GREY = "#1f5fa8", "#c0392b", "#2e8b57", "0.45"


class Arrow3D(FancyArrowPatch):
    def __init__(self, a, b, **kw):
        super().__init__((0, 0), (0, 0), **kw)
        self._a, self._b = a, b

    def do_3d_projection(self, renderer=None):
        xs, ys, zs = proj3d.proj_transform(*zip(self._a, self._b), self.axes.M)
        self.set_positions((xs[0], ys[0]), (xs[1], ys[1]))
        return min(zs)


def arrow(ax, a, b, color="k", lw=1.5):
    ax.add_artist(Arrow3D(a, b, arrowstyle="-|>", mutation_scale=14, color=color, lw=lw))


def lab(ax, pos, s, color="k", size=FS, **kw):
    ax.text(*pos, s, color=color, fontsize=size, ha="center", va="center", **kw)


fig = plt.figure(figsize=(14.0, 6.6))

# ------------------------------------------------------------------ (a) 3D
ax = fig.add_subplot(1, 2, 1, projection="3d")
g = np.array([[-0.3, -0.3], [5.2, -0.3], [5.2, 4.2], [-0.3, 4.2]])
ax.plot_trisurf(g[:, 0], g[:, 1], np.zeros(4), color="#eeeeee", alpha=0.6, linewidth=0)
O = np.zeros(3)
arrow(ax, O, [1.4, 0, 0]); arrow(ax, O, [0, 1.4, 0]); arrow(ax, O, [0, 0, 1.4])
lab(ax, [1.85, 0, 0], r"$e_1$"); lab(ax, [0, 1.85, 0], r"$e_2$"); lab(ax, [0, 0, 1.8], r"$e_3$")

P = np.array([p[0], p[1], h])
a1 = np.r_[R @ [1, 0], 0]; a2 = np.r_[R @ [0, 1], 0]; ez = np.array([0, 0, 1.0])
arrow(ax, P, P + 2.0 * a1, BLUE); arrow(ax, P, P + 2.0 * a2, BLUE); arrow(ax, P, P + 1.4 * ez, BLUE)
lab(ax, P + 2.45 * a1, r"$a_1$", BLUE)
lab(ax, P + 2.45 * a2, r"$a_2$", BLUE)
lab(ax, P + 1.85 * ez, r"$a_3=e_3$", BLUE)
ax.plot(*P, marker="o", color=BLUE, ms=6)
lab(ax, P - 1.15 * a1 + [0, 0, 0.1], r"$(p,h)$", BLUE)

# yaw angle: e_1 translated to the UAV and the arc from e_1 to a_1
ax.plot([P[0], P[0] + 2.0], [P[1], P[1]], [h, h], color=GREY, lw=1.0, ls="--")
t = np.linspace(0, phi, 30)
ax.plot(P[0] + 0.9 * np.cos(t), P[1] + 0.9 * np.sin(t), h + 0 * t, color=RED, lw=1.8)
lab(ax, [P[0] + 1.0 * np.cos(phi / 2), P[1] + 1.0 * np.sin(phi / 2), h + 0.5], r"$\varphi$", RED)


def spin(c, u, v, r, label, off):
    """Small curved arrow about the axis u x v, through about 240 degrees."""
    s = np.linspace(0.0, 4.2, 40)
    pts = c[:, None] + r * (np.outer(u, np.cos(s)) + np.outer(v, np.sin(s)))
    ax.plot(*pts[:, :-2], color="0.3", lw=1.0)
    ax.add_artist(Arrow3D(pts[:, -3], pts[:, -1], arrowstyle="-|>", mutation_scale=9, color="0.3", lw=1.0))
    lab(ax, c + off, label, "0.2", FSS)


spin(P + 1.6 * a1, a2, ez, 0.2, "roll", [0, 0, 0.5])
spin(P + 1.2 * a2, a1, ez, 0.2, "pitch", -0.6 * a1 + [0, 0, -0.1])
spin(P + 1.0 * ez, a1, a2, 0.2, "yaw", -0.6 * a1 + [0, 0, 0.15])

# vertical through p, ray and ground point
ax.plot([P[0], P[0]], [P[1], P[1]], [0, h], color=GREY, lw=1.0, ls=":")
ax.plot(p[0], p[1], 0, marker="*", color="k", ms=11)
lab(ax, [p[0] - 0.45, p[1] - 0.35, 0], r"$p$")
X = np.array([x[0], x[1], 0])
ax.plot(*zip(P, X), color=GREEN, lw=2.0)
ax.plot(x[0], x[1], 0, marker="o", color=GREEN, ms=6)
lab(ax, [x[0] + 0.55, x[1] - 0.45, 0], r"$S_z(y)$", GREEN)
ax.plot([p[0], x[0]], [p[1], x[1]], [0, 0], color=GREY, lw=1.0, ls="--")

# depression angle between the horizontal direction R_phi y and the ray
d_h = np.r_[Ry / np.linalg.norm(Ry), 0]
ax.plot(*zip(P, P + 2.1 * d_h), color=GREY, lw=1.0, ls="--")
d_r = (X - P) / np.linalg.norm(X - P)
s = np.linspace(0, 1, 30)
arc = np.array([(1 - u) * d_h + u * d_r for u in s]); arc /= np.linalg.norm(arc, axis=1)[:, None]
ax.plot(*(P + 1.7 * arc).T, color=GREEN, lw=1.5)
lab(ax, P + 2.05 * arc[18] + [0.1, 0, -0.1], r"$\beta$", GREEN)

ax.set_xlim(-0.3, 5.2); ax.set_ylim(-0.3, 4.2); ax.set_zlim(0, 5.4)
ax.set_box_aspect((5.5, 4.5, 5.4))
ax.view_init(elev=30, azim=-35)
ax.set_axis_off()
ax.text2D(0.5, -0.02, "(a)", transform=ax.transAxes, ha="center", fontsize=FS)

# ------------------------------------------------------------------ (b) top view
bx = fig.add_subplot(1, 2, 2)


def arr(a, b, color="k", lw=1.5):
    bx.annotate("", xy=b, xytext=a, arrowprops=dict(arrowstyle="-|>", color=color, lw=lw, mutation_scale=16))


arr((0, 0), (1.4, 0)); arr((0, 0), (0, 1.4))
bx.text(1.55, 0, r"$e_1$", fontsize=FS, va="center")
bx.text(0, 1.58, r"$e_2$", fontsize=FS, ha="center")
A1, A2 = R @ [1, 0], R @ [0, 1]
arr(p, p + 1.3 * A1, BLUE); arr(p, p + 1.3 * A2, BLUE)
bx.text(*(p + 1.25 * A1 + [0.15, -0.32]), r"$a_1=R_\varphi e_1$", color=BLUE, fontsize=FS, ha="left", va="center")
bx.text(*(p + 1.45 * A2), r"$a_2=R_\varphi e_2$", color=BLUE, fontsize=FS, ha="right", va="bottom")
bx.plot([p[0], p[0] + 1.5], [p[1], p[1]], color=GREY, lw=1.0, ls="--")
bx.add_patch(Arc(p, 1.5, 1.5, theta1=0, theta2=np.rad2deg(phi), color=RED, lw=1.8))
bx.text(p[0] + 0.98 * np.cos(phi / 2), p[1] + 0.98 * np.sin(phi / 2) - 0.05, r"$\varphi$",
        color=RED, fontsize=FS, ha="center", va="center")
bx.plot(*p, marker="*", color="k", ms=13)
bx.text(p[0] - 0.15, p[1] - 0.25, r"$p$", fontsize=FS, ha="right", va="top")
c1 = p + h * y[0] * A1
bx.plot([p[0], c1[0]], [p[1], c1[1]], color=GREEN, lw=1.0, ls="--")
bx.plot([c1[0], x[0]], [c1[1], x[1]], color=GREEN, lw=1.0, ls="--")
bx.text(*(p + 0.82 * (c1 - p) + 0.28 * np.array([-A1[1], A1[0]])), r"$h y_1 a_1$", color=GREEN, fontsize=FSS + 2, ha="center", va="center")
bx.text(*((c1 + x) / 2 + 0.3 * A1), r"$h y_2 a_2$", color=GREEN, fontsize=FSS + 2, ha="left", va="center")
arr(p, x, GREEN, 2.0)
bx.plot(*x, marker="o", color=GREEN, ms=6)
bx.text(x[0] + 0.12, x[1] + 0.05, r"$S_z(y)=p+h\,R_\varphi y$", color=GREEN, fontsize=FS, va="bottom")
mid = (p + x) / 2
nrm = np.array([-Ry[1], Ry[0]]) / np.linalg.norm(Ry)        # left of the ray
ang = np.rad2deg(np.arctan2(Ry[1], Ry[0]))
bx.text(*(mid + 0.32 * nrm), r"$h|y|=h\cot\beta$", color=GREEN, fontsize=FSS + 2,
        rotation=ang, rotation_mode="anchor", ha="center", va="bottom")
bx.set_aspect("equal"); bx.set_xlim(-0.6, 7.2); bx.set_ylim(-0.6, 4.6); bx.axis("off")
bx.text(3.3, -0.55, "(b)", fontsize=FS, ha="center")

fig.tight_layout()
fig.savefig("fig_frames.pdf", bbox_inches="tight")
fig.savefig("fig_frames.png", dpi=110, bbox_inches="tight")
print("written fig_frames.pdf")
