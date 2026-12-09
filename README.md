# Glasby–Paseman Peaks: Lean 4.30.0 source and Linux proof cache

This development corresponds to the frozen preprint [Peaks and Gaussian Limits for Powered Binomial-Sum Ratios](https://doi.org/10.5281/zenodo.22542574). The main peak proof uses the unshifted nearest integer in the manuscript's master expansion. The cited square-unit exact peak uses the same X and Y polynomials, coefficient formulas, lower-coefficient dominance, and the resulting strict negative sign.

Check `SHA256SUMS` before building or reusing project objects. Use Lean 4.30.0 commit `d024af099ca4bf2c86f649261ebf59565dc8c622` and the dependency revisions in `bootstrap/lake-manifest.json`. The paired object archive contains Linux x86_64 project objects, the source archive binding, and the proof audit inventory.

Use `rebuild-native-cache.py glasby` with `--toolchain`, `--packages`, `--cache`, and `--receipt`. Add `--fresh --kernel-replay` for a source rebuild with exact root replay. For object replay, set `LEAN_PATH` to the project object directory followed by the pinned dependency libraries, and pass each exact module listed in `comparison/glasby-modules.txt` to `leanchecker --verbose`. The development's Windows wrapper selects the 96-module source inventory.

The current release scope covers 96 modules and 264 named axiom checks. See `comparison/manuscript-semantic-map.tsv` and the Lean route checks under `author-check/`.

## License

The software uses the MIT License in `LICENSE`.
