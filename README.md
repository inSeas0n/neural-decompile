<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="NeuralDecompile v2.2.0 — Dual-Lane Pure-Init Lean 4.37.0 Palomar 7/7, Mathlib4 v4.36.0, Sparse Tropical Microscopes (4.4a–4.4h), 62 Exact PEP SOS Schedules &amp; Rust Preorder E-Graph" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="lean/lean-toolchain"><img src="https://img.shields.io/badge/Lean_4.37.0-1%2C024_Pure--Init_%7C_0_Choice-1A73E8?style=flat-square" alt="Lean 4.37.0 Pure-Init"></a>
  <a href="comparator.json"><img src="https://img.shields.io/badge/Palomar-7%2F7_KERNEL__PARANOID-00A859?style=flat-square" alt="Palomar 7/7"></a>
  <a href="formal/"><img src="https://img.shields.io/badge/Mathlib4_v4.36.0-36_theorems_%7C_0_sorry-6D28D9?style=flat-square" alt="Mathlib4 v4.36.0"></a>
  <a href="rust/egg_simplifier/"><img src="https://img.shields.io/badge/Rust_E--Graph-20%2F20_Golden_Vectors-EA580C?style=flat-square" alt="Rust Preorder E-Graph"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT-334155?style=flat-square" alt="License: MIT"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar II · Silicon & Neural Compilers](https://jordanendres.com) · [Agent Index](llms.txt) · [All Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# NeuralDecompile (`v2.2.0`)

Witness-first neural-to-Lean-4 decompilation system. NeuralDecompile trains FP64 differentiable PEP BMI and sparse input-concave tropical circuits, polishes them via SciPy L-BFGS-B / LOO pruning, snaps constants over $`\mathbb{Q} \to \mathbb{Q}(\sqrt{d}) \to \mathbb{Q}(\zeta_n)`$, checks every bound against CVXPY/CLARABEL SDPs and Z3-CEGIS, and emits proof-carrying Lean 4 certificates backed by an offline Rust preorder e-graph.

## Dual-Lane Formal Verification

| Lane | Toolchain | Theorems (`0` `sorry`) | Axioms | Verified Scope |
| :--- | :--- | :---: | :--- | :--- |
| **Lane 2 (`lean/`)** | Pure-`Init` `v4.37.0` (`0` deps) | **1,024** (`+80` Challenge pins) | `615` `[]`, `409` `[propext]`, **`0` Choice** | `SignLattice` (`57`), `PreorderSoundness` (`31`), `WitnessSOS` (`33`), `TropicalMicroscope` `4.4a–4.4h` (`240` across `5` modules), `PepScheduleCore` (`38`), `PepSchedules` (`614` across `62` certs), `NonVacuity` (`11`), `20` golden vectors, `36` negs |
| **Lane 1 (`formal/`)** | Mathlib4 `v4.36.0` (untouched) | **36** (`11` files) | Standard Mathlib4 | Silver $`T=3`$ ($`\mathbb{Q}(\sqrt{2})`$), Nesterov NAG, Heavy-Ball, Polyak–PL, $`2\times 2`$ Böttcher–Wenzel, Motzkin/Nesbitt, Schur/Sylvester, $`C_4`$ |

Lane 2 passes **Palomar 7/7 `KERNEL_PARANOID`** (`con-leche`, `con-ron`, `kernel6-trusted-closure`, `kernel7-qed-leaf`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`) across all `80` Challenge headline theorems ([formalization.yaml](formalization.yaml), [comparator.json](comparator.json)).

## v2.2.0, v2.1.0 & v2.0.0 Breakthrough Promotions

1. **Universal Sparse Tropical Microscopes `4.4a–4.4h` ([TropicalMicroscope.lean](lean/NeuralDecompileCert/TropicalMicroscope.lean), [V21](lean/NeuralDecompileCert/TropicalMicroscopeV21.lean), [V22F](lean/NeuralDecompileCert/TropicalMicroscopeV22F.lean), [V22G](lean/NeuralDecompileCert/TropicalMicroscopeV22G.lean), [V22H](lean/NeuralDecompileCert/TropicalMicroscopeV22H.lean)):**
   - **Targets `4.4a–4.4e` (`v2.0–v2.1`):** General $`Q_{\max}`$, triangle-free Mantel–Nosal, Merris/Das Laplacian, plus universal monotone $`k`$-step $`A^2`$ (`R_max <= Q_max`) and Signless Laplacian $`Q=D+A`$ (`Q_3 <= Q_2 <= Merris`) towers.
   - **Target `4.4f` (Exact-Rational Step-1 Collatz–Wielandt Sandwich):** Arbitrary-$`n`$ zero-division `prodExcept2` proof of `cw_quad_upper_sound` & odd-step $`A^2`$ commutation (`cw_a2_step1_upper_monotone`), beating `v2.1` $`R_{\max}`$ on `93.67%` (`82.80%` gap cut) and $`Q_3`$ on `93.83%` across `1,200` graphs (`0` violations, Z3 `6/6`).
   - **Target `4.4g` (Fractional Clique-Deflated Laplacian Sandwich):** Exact Lagrange clique identity (`clique_edgeSum_eq_lagrange`) + `laplacian_cw_cliqueDeflated_upper`, hitting `10/10` exact $`\mu_1(K_n)=n`$ ($`K_3..K_{12}`$), `94.50%` holdout / `100.0%` clustered beats over $`Q_3`$, and `73.17%` beats over `min(Q_3, tri_lap, n)` (`0` violations across `1,600` graphs, Z3 `5/5`).
   - **Target `4.4h` (Normalized Laplacian & Constructive Irregular-Graph Hoffman Chromatic Theorem):** Universal `norm_laplacian_cw_cliqueDeflated_upper`, `hoffman_indep_vol_bound` ($`p W_S \le (p-q) W`$), and `hoffman_chromatic_lower_bound` ($`p \le c(p-q)`$, $`\chi(G) \ge 3`$ whenever $`p < 2q`$) for arbitrary regular/irregular graphs with zero eigenvalues/Mathlib (`10/10` exact $`K_3..K_{12}`$, `92.58%` holdout / `99.75%` clustered beat universal `2`, `0` violations across `1,600` graphs, Z3 `5/5` incl. `41/41` 4-vertex graphs).
2. **62 Exact Integer PEP SOS Schedules ([PepScheduleCore.lean](lean/NeuralDecompileCert/PepScheduleCore.lean), [PepSchedules.lean](lean/NeuralDecompileCert/PepSchedules.lean), [V22Phase1..3](lean/NeuralDecompileCert/Pep/V22Phase3.lean)):**
   - **Nonconvex $`F_{-1,1}`$ (`10` certs, $`T = 2..6`$ GD & Momentum):** Kernel-checked strict Momentum wins over BOTH constant $`h=1`$ and optimal variable-stepsize GD ($`h=2/\sqrt{3}`$) at every $`T \in \{2..6\}`$ (at $`T=6`$: $`C_6 = 10.240058 > 10237605/1000000 > 1+16/\sqrt{3}`$).
   - **Convex $`F_{0,1}`$ Optimal (`2`) & Anytime GD/Momentum (`37` certs, $`T = 3..10`$):** Exact integer split-SOS (`quadForm_nonneg_of_split_sos_cert`, `0` `set_option`) certifying Convex Momentum Anytime $`T=3`$ (beating Silver $`T=3`$ `3/3`), $`T=5`$ (`+22.8%` over `v2.1` GD), $`T=7`$ (beating Silver $`T=7`$ `7/7`), and **$T=10$ (`[7.99..119.49]`, beating Altschuler–Parrilo Silver $T=15$ prefix `[7.66..67.95]` at ALL `10/10` horizons, `7.58x` at $K=8$, `1.76x` at $K=10$)**.
   - **Strongly Convex $`F_{\mu,1}`$ Momentum Anytime (`13` certs):** First Pure-`Init` exact integer SOS certificates for $`\kappa=10`$ ($`T=3, 5`$, up to `179.47`, `12.06x` vs `optGD`, `9.12x` vs Nesterov, `2.31x` vs `constGD(1.45)`) and ill-conditioned $`\kappa=100`$ ($`T=5`$, `[8.08..52.09]`, beating `optGD` `21.32x`, Nesterov `15.62x`, and `constGD(1.5)` `1.504x` at ALL `5/5` horizons).

## Rust Preorder E-Graph & Differential Parity

The offline Rust engine ([preorder.rs](rust/egg_simplifier/src/preorder.rs), `egg` 0.11, `8` tests) implements 3-state abstract sign tracking (`Pos`/`NonNeg`/`Unknown`), contextual monotonic lifting, and witness-tagged BFS preorder saturation:

- [EmitGoldenVectors.lean](lean/EmitGoldenVectors.lean) emits **20 deterministic JSON vectors** ([golden_vectors.json](artifacts/golden_vectors.json), SHA-256 pinned in [golden_vectors.json.sha256](artifacts/golden_vectors.json.sha256)).
- [test_lean_rust_golden_parity.py](tests/test_lean_rust_golden_parity.py) drives all `20/20` vectors against the compiled Rust `egg_simplifier` binary and Python `neural_decompile.{egraph,cegis,rationalize}`.
- [test_public_hygiene_and_z3.py](tests/test_public_hygiene_and_z3.py) checks Z3 5.5.0 soundness (`unsat`), dropped-guard sharpness (`sat`), anti-Goodhart receipt laws, and zero-PII hygiene.

## RTX `sm_89` FP64 Discovery Receipt

[run_gpu_discovery_receipt.py](scripts/run_gpu_discovery_receipt.py) benchmarks `7` PEP BMI & Lyapunov problems on `RTX 4070 Ti SUPER` (`sm_89`, `22.46 MiB` peak VRAM, automatic CPU fallback) with CVXPY/CLARABEL exact SDP anchors ([gpu_discovery_receipt.json](artifacts/gpu_discovery_receipt.json)):

| Problem | Discovered / Exact $`C_T`$ | SDP Anchor | BMI Residual | SDP Gap |
| :--- | :--- | :---: | :---: | :---: |
| NonConvex $`F_{-L,L}`$, $`T=1`$, $`h=[1]`$ | `5/2` (`2.500000`) | `2.500000` | `3.1e-16` | `8.9e-10` |
| NonConvex $`F_{-L,L}`$, $`T=2`$, $`h=[1,1]`$ | `4` (`4.000000`) | `4.000000` | `1.4e-15` | `3.9e-09` |
| NonConvex $`F_{-L,L}`$, $`T=1`$, free $`h^{\ast}`$ | $`h^{\ast}\approx 1.154700`$, `2.539601` | `2.539601` | `7.0e-16` | `1.0e-08` |
| Convex $`F_{0,L}`$, $`T=1`$, $`h=[3/2]`$ | `8` (`7.999977`) | `8.000000` | `1.0e-15` | `2.3e-05` |
| Convex $`F_{0,L}`$, $`T=2`$, $`h=[3/2,3/2]`$ | `14` (`14.000000`) | `14.000000` | `2.9e-15` | `1.2e-07` |
| Convex Silver $`F_{0,L}`$, $`T=3`$ | `8*sqrt(2) + 11` (`22.313708`) | `22.313709` | `8.9e-11` | `7.2e-08` |
| Heavy-Ball $`s \in [0.25, 0.75]`$ | `5/5` SDP + Lessard 3-cycle | `optimal` | `6.4e-04` | `0` U-curve |

Anti-Goodhart summary (`n_support = 7 >= 5`): cross-problem rate Pearson $`r = 1.000000`$, trajectory $`\log_{10}(\text{BMI})`$-vs-$`\log_{10}(\text{SDP gap})`$ Pearson $`r = 0.9131 \ge 0.85`$, `0` U-curve divergences.

## Quick Verification

```bash
# 1. Lane 2: Pure-Init Lean 4.37.0 build, axioms, challenge & golden vectors
cd lean && lake build
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true Challenge.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
cd .. && (cd artifacts && sha256sum -c golden_vectors.json.sha256)

# 2. Rust preorder e-graph tests & release binary
cargo test --manifest-path rust/egg_simplifier/Cargo.toml --locked
cargo build --release --manifest-path rust/egg_simplifier/Cargo.toml --locked

# 3. Fast CPU Python differential parity, Z3, Tropical Microscopes, PEP SOS & hygiene (no GPU)
ruff check src/ tests/ scripts/
pytest -q tests/test_lean_rust_golden_parity.py tests/test_diffo_golden_parity.py \
  tests/test_preorder_egraph.py tests/test_hpr2_resolver.py tests/test_ir.py \
  tests/test_public_hygiene_and_z3.py tests/test_tropical_microscope_v2.py \
  tests/test_pep_anytime_v2.py tests/test_v22_phase123_parity.py
```

Optional HPR2 Mathlib premise lookup is strictly opt-in via `NEURAL_DECOMPILE_HPR2_PATH` (`DEFAULT_HPR2_PATH = None`).

## Attribution & Non-Affiliation

Authored by **Jordan D. Endres** (Independent Researcher, Madison, WI · ORCID [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X) · [jordanendres.com](https://jordanendres.com)) with AI assistance from Antigravity (**Gemini 4 Neon xHigh**). Licensed under [MIT](LICENSE). Archival DOIs: `v2.2.0` [`10.5281/zenodo.25838810`](https://doi.org/10.5281/zenodo.25838810) · Concept [`10.5281/zenodo.25552906`](https://doi.org/10.5281/zenodo.25552906) · `v2.1.0` [`10.5281/zenodo.25827092`](https://doi.org/10.5281/zenodo.25827092) · `v2.0.0` [`10.5281/zenodo.25824993`](https://doi.org/10.5281/zenodo.25824993) · `v1.0.0` [`10.5281/zenodo.25552907`](https://doi.org/10.5281/zenodo.25552907).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., Springer Nature / Nature Portfolio, NVIDIA Corporation, AMD, Meta Platforms, or the Rust Foundation. Preprints and software releases are self-published independent technical artifacts; any references to Gemini, PyTorch, CUDA, or Rust tools denote third-party software used or evaluated, and all trademarks belong to their respective owners.
