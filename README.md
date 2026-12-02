# Free-space UAV localization on building-footprint maps

Supplementary code for the paper

> P. Dau The, *A Free-Space Variational Principle for UAV Localization on
> Building-Footprint Maps with Unknown Heights* (submitted).

## Contents

- `numerics/verify_free_space.py` — the synthetic scene of Section 8 and every
  number quoted there (output in `numerics/results.txt`).
- `numerics/make_frames.py` — Figure 1 (frames and angles); `numerics/make_figure.py` — Figure 2 (the test scene).
- `lean/` — Lean 4 / Mathlib formalisation of the geometric, algebraic and
  one-dimensional parts of the proofs (48 theorems, no `sorry`); see
  `lean/README.md` for the correspondence with the statements of the paper and
  for what is not formalised.

## Running the numerics

```
pip install numpy scipy shapely matplotlib
cd numerics
python verify_free_space.py > results.txt
python make_figure.py
python make_frames.py
```

## Building the Lean files

```
cd lean
lake exe cache get   # optional, downloads compiled Mathlib
lake build
```

## License

MIT.
