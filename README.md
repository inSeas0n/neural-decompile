<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="NeuralDecompile v2.1.0 — Dual-Lane Pure-Init Lean 4.37.0 Palomar 5/5, Mathlib4 v4.36.0, Monotone Tropical Microscopes, Exact PEP SOS Schedules &amp; Rust Preorder E-Graph" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="lean/lean-toolchain"><img src="https://img.shields.io/badge/Lean_4.37.0-522_Pure--Init_%7C_0_Choice-1A73E8?style=flat-square" alt="Lean 4.37.0 Pure-Init"></a>
  <a href="comparator.json"><img src="https://img.shields.io/badge/Palomar-5%2F5_KERNEL__PARANOID-00A859?style=flat-square" alt="Palomar 5/5"></a>
  <a href="formal/"><img src="https://img.shields.io/badge/Mathlib4_v4.36.0-36_theorems_%7C_0_sorry-6D28D9?style=flat-square" alt="Mathlib4 v4.36.0"></a>
  <a href="rust/egg_simplifier/"><img src="https://img.shields.io/badge/Rust_E--Graph-20%2F20_Golden_Vectors-EA580C?style=flat-square" alt="Rust Preorder E-Graph"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT-334155?style=flat-square" alt="License: MIT"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar II · Silicon & Neural Compilers](https://jordanendres.com) · [Agent Index](llms.txt) · [All Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# NeuralDecompile (`v2.1.0`)

Witness-first neural-to-Lean-4 decompilation system. NeuralDecompile trains FP64 differentiable PEP BMI and sparse input-concave tropical circuits, polishes them via SciPy L-BFGS-B / LOO pruning, snaps constants over $`\mathbb{Q} \to \mathbb{Q}(\sqrt{d}) \to \mathbb{Q}(\zeta_n)`$, checks every bound against CVXPY/CLARABEL SDPs and Z3-CEGIS, and emits proof-carrying Lean 4 certificates backed by an offline Rust preorder e-graph.

## Dual-Lane Formal Verification

| Lane | Toolchain | Theorems (`0` `sorry`) | Axioms | Verified Scope |
| :--- | :--- | :---: | :--- | :--- |
| **Lane 2 (`lean/`)** | Pure-`Init` `v4.37.0` (`0` deps) | **522** (`+58` Challenge pins) | `254` `[]`, `268` `[propext]`, **`0` Choice** | `SignLattice` (`57`), `PreorderSoundness` (`31`), `WitnessSOS` (`33`), `TropicalMicroscope` (`73`), `TropicalMicroscopeV21` (`47`), `PepScheduleCore` (`37`), `PepSchedules` (`235` across `22` certs), `NonVacuity` (`9`), `20` golden vectors, `18` negs |
| **Lane 1 (`formal/`)** | Mathlib4 `v4.36.0` (untouched) | **36** (`11` files) | Standard Mathlib4 | Silver $`T=3`$ ($`\mathbb{Q}(\sqrt{2})`$), Nesterov NAG, Heavy-Ball, Polyak–PL, $`2\times 2`$ Böttcher–Wenzel, Motzkin/Nesbitt, Schur/Sylvester, $`C_4`$ |

Lane 2 passes **Palomar 5/5 `KERNEL_PARANOID`** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`) across all `58` Challenge headline theorems ([formalization.yaml](formalization.yaml), [comparator.json](comparator.json)).

## v2.1.0 & v2.0.0 Breakthrough Promotions

1. **Universal Monotone Higher-Order Tropical Microscopes ([TropicalMicroscope.lean](lean/NeuralDecompileCert/TropicalMicroscope.lean), [TropicalMicroscopeV21.lean](lean/NeuralDecompileCert/TropicalMicroscopeV21.lean), [tropical_microscope.py](src/neural_decompile/tropical_microscope.py), [v2.0 receipt](artifacts/tropical_microscope_v2_receipt.json), [v2.1 receipt](artifacts/tropical_microscope_v21_receipt.json)):**
   - **Targets 4.4a–4.4c:** General connected $`Q_{\max}`$ (`81.98%` strict beat vs Hong–Perron), triangle-free Mantel–Nosal $`\min(m, P_{\max})`$ (`69.72%` beat + $`K_3`$ guard necessity `neg_10`), and Laplacian $`\min(\text{Merris}, \text{tri\_lap})`$ (`95.22%` beat vs $`2\Delta`$, `62.86%` vs $`\min(n, 2\Delta)`$).
   - **Target 4.4d ($`k`$-Step Iterated $`A^2`$ Monotone Tower):** Universal monotone tightening `iterA2Bound G (k + 1) ≤ iterA2Bound G k` yielding $`R_{\max} \le Q_{\max} \le S_{\max} \le \min(2m-(n-1), P_{\max}, \Delta^2)`$, beating $`Q_{\max}`$ on `79.90%` (`330/413`) of integer-improvable holdout graphs (`45.31%` further gap reduction; `92.00%` vs Hong–Perron, `0` violations) with concrete $`n=6`$ witness $`R_{\max}=8 < 9=Q_{\max}`$.
   - **Target 4.4e ($`k`$-Step Signless Laplacian $`Q=D+A`$ Monotone Tower):** Universal $`x^\top L x \le |x|^\top Q |x|`$ and `iterQBound G (k + 1) ≤ iterQBound G k` bounding both $`q_1(G)`$ and $`\mu_1(G)`$ via $`Q_3 \le Q_2 \le \text{Merris} \le 2\Delta`$ and $`\min(Q_2, \text{tri\_lap}) \le \min(\text{Merris}, \text{tri\_lap}) \le \min(n, 2\Delta)`$ (`64.09%`/`83.40%` strict beats on $`q_1`$ holdouts) plus strict witnesses $`5 < 6`$ and $`Q_3=11 < Q_2=12 < \text{Merris}=13`$.
2. **Exact Integer Nonconvex $`T=2..5`$ Momentum & Convex Anytime $`T=3..5`$ PEP SOS Schedules ([PepScheduleCore.lean](lean/NeuralDecompileCert/PepScheduleCore.lean), [PepSchedules.lean](lean/NeuralDecompileCert/PepSchedules.lean), [discover_pep_t5_exact.py](scripts/discover_pep_t5_exact.py), [pep_anytime.py](src/neural_decompile/pep_anytime.py), [v2.1 receipt](artifacts/pep_anytime_v21_receipt.json)):**
   - **Nonconvex $`F_{-1,1}`$ (`8` certs, $`T = 2..5`$ GD & Momentum):** Exact integer `buildSosMat == dualMat`, `f_elim == 0`, and kernel-checked strict wins of Nonconvex Momentum over BOTH constant $`h=1`$ GD and optimal variable-stepsize GD ($`h = 2/\sqrt{3}`$) at every $`T \in \{2, 3, 4, 5\}`$ (at $`T=5`$: $`C_5 = 8.700778 > 869801/100000 > 1 + 40/(3\sqrt{3})`$).
   - **Convex $`F_{0,1}`$ Optimal (`2` certs, $`T = 4, 5`$) & Anytime (`12` certs, $`T = 3, 4, 5`$):** Exact integer SOS dual certificates including Convex Anytime $`T = 3`$ strictly beating Silver $`T = 3`$ at every $`K \in \{1, 2, 3\}`$ and Convex Anytime $`T = 5`$ achieving $`7.9967`$ at $`K=1`$ (near global 1-step supremum $`8`$) while strictly beating constant $`h=3/2`$ at ALL $`K \in \{2, 3, 4, 5\}`$ (`14.31, 20.79, 27.78, 38.54` vs `14, 20, 26, 32`), plus `5` PEP negative controls (`neg_12..neg_15`, `neg_18`).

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
  tests/test_pep_anytime_v2.py
```

Optional HPR2 Mathlib premise lookup is strictly opt-in via `NEURAL_DECOMPILE_HPR2_PATH` (`DEFAULT_HPR2_PATH = None`).

## Attribution & Non-Affiliation

Authored by **Jordan D. Endres** (Independent Researcher, Madison, WI · ORCID [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X) · [jordanendres.com](https://jordanendres.com)) with AI assistance from Antigravity (**Gemini 4 Neon xHigh**). Licensed under [MIT](LICENSE). Archival DOIs: Concept [`10.5281/zenodo.25552906`](https://doi.org/10.5281/zenodo.25552906) · `v2.0.0` [`10.5281/zenodo.25824993`](https://doi.org/10.5281/zenodo.25824993) · `v1.0.0` [`10.5281/zenodo.25552907`](https://doi.org/10.5281/zenodo.25552907).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., Springer Nature / Nature Portfolio, NVIDIA Corporation, AMD, Meta Platforms, or the Rust Foundation. Preprints and software releases are self-published independent technical artifacts; any references to Gemini, PyTorch, CUDA, or Rust tools denote third-party software used or evaluated, and all trademarks belong to their respective owners.
