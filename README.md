# Free-space UAV localization on building-footprint maps

Supplementary code for the paper

> P. Dau The, *A free-space variational principle and certified branch and bound for
> UAV localization on building-footprint maps with unknown heights* (manuscript, 2026).

## Contents

- `numerics/verify_free_space.py` — the synthetic scene of Section 9 and every
  number quoted there except Tables 4 to 6 and the random scenes (output in `numerics/results.txt`).
- `numerics/verify_scan.py` — Table 4, discrete scans with bounded range noise
  (output in `numerics/results_scan.txt`); it imports the scene from
  `numerics/scene.py`, the first part of `verify_free_space.py` as a module.
- `numerics/certify_bnb.py` — Table 5, the certified branch and bound (Algorithm 1)
  (output in `numerics/results_bnb.txt`, a few minutes).
- `numerics/heights.py` — Table 6, heights from a scan (output in `numerics/results_heights.txt`).
- `numerics/random_scenes.py` — Algorithm 1 on 40 random scenes (output in `numerics/results_random.txt`).
- `numerics/make_frames.py` — Figure 1 (frames and angles);
  `numerics/make_fig_Y2.py` — Figure 2 (the data $Y$ in the plane of bearings, with the
  heights and the contact set) and the value $J(p',h^*,\varphi^*)$ quoted before it;
  `numerics/make_figure.py` — a top view of the test scene (not in the paper).
- `lean/` — Lean 4 / Mathlib formalisation of the geometric, algebraic and
  one-dimensional parts of the proofs, and of Section 8 (74 theorems, no `sorry`); see
  `lean/README.md` for the correspondence with the statements of the paper and
  for what is not formalised.

## Running the numerics

```
pip install numpy scipy shapely matplotlib
cd numerics
python verify_free_space.py > results.txt
python verify_scan.py > results_scan.txt
python certify_bnb.py > results_bnb.txt
python heights.py > results_heights.txt
python random_scenes.py > results_random.txt
python make_figure.py
python make_frames.py
python make_fig_Y2.py
```

## Building the Lean files

```
cd lean
lake exe cache get   # optional, downloads compiled Mathlib
lake build
```

## License

MIT.
