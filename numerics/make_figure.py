"""Figure 1 of the paper: the test scene seen from above."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from shapely.geometry import LineString, MultiLineString
import verify_free_space as v   # runs the checks once; the scene lives there


def draw(ax, geom, **kw):
    for g in getattr(geom, "geoms", [geom]):
        if g.geom_type == "Polygon":
            x, y = g.exterior.xy
            ax.fill(x, y, **kw)
            for r in g.interiors:
                xr, yr = r.xy
                ax.fill(xr, yr, color="#e8e8e8")


def lines(geom):
    out = []
    for g in getattr(geom, "geoms", [geom]):
        if isinstance(g, LineString):
            out.append(g)
        elif isinstance(g, MultiLineString):
            out.extend(g.geoms)
    return out


fig, ax = plt.subplots(figsize=(5.6, 5.6))
fov = v.fov(v.P_STAR, v.H_STAR)
draw(ax, fov, color="#e8e8e8", lw=0)
draw(ax, v.E, color="#cfe3f5", lw=0)
for b, H in v.BLOCKS:
    draw(ax, b, color="#6d6d6d", lw=0)
    c = b.centroid
    ax.text(c.x, c.y, f"{H:.0f} m", ha="center", va="center", color="white", fontsize=8)
for b, H in v.UNMAPPED:
    draw(ax, b, color="black", lw=0)
for ln in lines(v.E.boundary.intersection(v.K.boundary)):
    x, y = ln.xy
    ax.plot(x, y, color="#c0392b", lw=2.4, solid_capstyle="butt")
x, y = fov.exterior.xy
ax.plot(x, y, color="#888888", lw=0.8)
ax.plot(*v.P_STAR, marker="*", color="black", ms=11)
ax.set_aspect("equal"); ax.set_xlim(-55, 60); ax.set_ylim(-58, 56)
ax.set_xlabel("x [m]"); ax.set_ylabel("y [m]")
fig.tight_layout()
fig.savefig("fig_scene.pdf")
print("written fig_scene.pdf")
