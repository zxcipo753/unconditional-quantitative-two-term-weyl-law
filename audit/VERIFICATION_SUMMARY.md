# Verification Summary — `TwoTermWeylLawLean` 5.1.0 (`v3.0.0` Release)

## Scope Statement (Conditional Reductions)

`TwoTermWeylLawLean` 5.1.0 proves **conditional implications** for formal versions of Theorems A through E of *Quantitative Two-Term Weyl Laws on Smooth Bounded Euclidean Domains*; it is **not** an unconditional formalization of the analytic, microlocal, and real-algebraic arguments of the manuscript.

- **`Weyl.v51_full_five_targets`**: `LocalAndGeometricInterfaces → TheoremA ∧ TheoremB ∧ FullTheoremC ∧ FullTheoremD ∧ FullTheoremE` (takes a bundle of twelve explicit analytic/microlocal/geometric interface hypotheses).
- **`Weyl.v51_full_five_targets_with_nonlocal_robin`**: adds fixed scalar nonlocal Robin operator bounds (`NonlocalRobinOperatorC`) and quantitative rates (`ScalarOperatorD`).
- **`Weyl.v51_full_five_targets_with_operators`**: under the additional vector input bundle `Weyl.VectorWall.MatrixInputs`, proves arbitrary-rank weighted and projector trace-norm bounds uniform on fixed operator-norm balls (`UniformC`) and per-problem rates (`OperatorD`).

These machine checks certify the internal conditional proofs and axiom cleanliness. They do **not** prove the external interface hypotheses, nor do definitional specification gates substitute for mathematical comparison with the prose manuscript.

## Frozen Source Manifest

- Toolchain: Lean `4.37.0`, Lake `5.0.0-src+8ace68f`, Mathlib revision `cbec901b2bf1156bb0dda5565e84fc4c71c18fb7`.
- Anchored files: `1,508` exact SHA-256 digests recorded in `sources_sha256.txt` (`1,504` library `.lean` modules, `checks/final_r10/SpecAndAxiomAudit.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`).
- Static lexical audit across all `1,504` library modules: `0` `sorry`, `0` custom `axiom`, `0` `native_decide`, `0` `unsafe`.

## Four-Stage Check Results

1. **Specification gates & module-wide axiom sweep (`spec_axiom_audit.log`)**:
   - Command: `lake env lean checks/final_r10/SpecAndAxiomAudit.lean`
   - Result: `EXIT_CODE: 0`; verified definitional `rfl` gates for formal Theorems A–E, `ForAllCRemainders`, `ScalarOperatorFamily`, `OperatorFamily`, `ScalarOperatorD`, `OperatorD`, `UniformC`, `NonlocalRobinOperatorC`, `Realizes`, `Allowed`, `weighted`, `MatrixInputs`, plus the twelve-field `LocalAndGeometricInterfaces` equivalence; audited `1,504` modules, `21,122` non-unsafe constant entries (`21,064` distinct names), axioms strictly `[propext, Classical.choice, Quot.sound]`.
2. **Stage 1 — Strict Lean 4 build (`k1_lake_wfail.log`)**:
   - Command: `lake --wfail build TwoTermWeylLawLean`
   - Result: `EXIT_CODE: 0` (`21,459` jobs).
3. **Stage 2 — Fresh C++ kernel replay (`k2_leanchecker.log`)**:
   - Command: `lake env leanchecker --fresh TwoTermWeylLawLean`
   - Result: `EXIT_CODE: 0` (`real 3575.89s`).
4. **Stage 3 — Paranoid C++ kernel replay (`k3_leanchecker_paranoid.log`)**:
   - Command: `lake env leanchecker-paranoid --fresh TwoTermWeylLawLean`
   - Result: `EXIT_CODE: 0` (`real 4604.05s`).
5. **Stage 4 — Independent Rust kernel verification (`k4_nanoda.stdout`, `k4_nanoda.stderr`, `k4_export.stderr`, `export_inventory.txt`)**:
   - Clean declaration-only root list: `clean_safe_consts_spotless.txt` (`21,018` pure non-partial declaration names).
   - Export stderr: `0` bytes (`k4_export.stderr`, zero panics).
   - Raw NDJSON SHA-256: `09dc100894d7533bf8d0a6171c8cfa18cdc9152f7e30f6a2f1a975892deac1d4`.
   - Compressed export (`weyl_v51_spotless_export.ndjson.gz`, attached to GitHub `v3.0.0` Release) SHA-256: `3a8e87a3ff377ae19e856b6bd120ff20aeda9519ca8e98b8e13e312829846d06`.
   - Rust `nanoda_bin` command: `lake env nanoda_bin checks/final_v51_clean/nanoda_config.json` (`unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`) -> `EXIT_CODE: 0` (`real 738.37s`; `113,707` declarations checked with zero errors).
   - Direct Python stream inventory (`export_inventory.txt`): independently verified both SHA-256 digests, confirmed strictly `['Classical.choice', 'Quot.sound', 'propext']` in the stream, and verified stream membership of all three master implication theorems (`Weyl.v51_full_five_targets`, `Weyl.v51_full_five_targets_with_nonlocal_robin`, `Weyl.v51_full_five_targets_with_operators`) and all eleven target/interface predicates.
