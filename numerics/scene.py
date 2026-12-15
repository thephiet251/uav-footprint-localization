"""The synthetic scene of Section 8, as a module.

These are the first lines of verify_free_space.py (scene, field of view,
visible ground E, rigid motions), split out so that verify_scan.py and the
figure scripts can import the scene without running every check."""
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


