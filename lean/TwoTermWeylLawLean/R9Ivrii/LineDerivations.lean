module
public import TwoTermWeylLawLean.R9Ivrii.PathDerivations

/-! ## Adapted derivations in the actual fraction field of phase series -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n}
    (L : Type) [Field L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem phase_constants (n : ℕ) (L : Type) [Field L] [Algebra (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L] (r : ℝ) :
    algebraMap (R n) L (C r) = algebraMap ℝ L r := by
  rw [c_eq_algebraMap,← IsScalarTower.algebraMap_apply]

theorem line_derivations
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0) :
    let ι := algebraMap (R n) L
    ∃ W : Vars n → Weights n, ∃ D : Vars n → Derivation ℤ L L,
      TotalFrame W ∧ (∀ i f, D i (ι f) = ι (vary (W i) f)) ∧
      (∀ i j, D i (ι (c j)) = (Pi.single i 1 : Vars n → L) j) ∧
      DiffClosed D (lineField ℝ ι c).toSubfield := by
  let _ : IsDomain (R n) := NoZeroDivisors.to_isDomain _
  let ι := algebraMap (R n) L
  obtain ⟨W,hw,hW⟩ := coordinate_frame c hc
  choose D hD using fun i => fraction_variation L (vary (W i))
  have hd (i j) : D i (ι (c j)) = (Pi.single i 1 : Vars n → L) j := by
    rw [hD,hW]
    by_cases h : j = i
    · rw [h,Pi.single_eq_same,Pi.single_eq_same,map_one]
    · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]
  refine ⟨W,D,hw,hD,hd,initial_stable ?_ hd⟩
  intro i r
  rw [← phase_constants n L,hD,vary_const,map_zero]

theorem stable_prefixes (h : Valid q P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0) :
    let ι := algebraMap (R n) L
    ∃ W : Vars n → Weights n, ∃ D : Vars n → Derivation ℤ L L,
      TotalFrame W ∧ (∀ i f, D i (ι f) = ι (vary (W i) f)) ∧
      (∀ i j, D i (ι (c j)) = (Pi.single i 1 : Vars n → L) j) ∧
      ∀ r ≤ q, DiffClosed D (pathField ℝ ι c r P).toSubfield := by
  obtain ⟨W,D,hW,hD,hd,hf⟩ := line_derivations L hc
  refine ⟨W,D,hW,hD,hd,fun r hr => ?_⟩
  exact path_stable (h.prefix hr) (IsFractionRing.injective _ _)
    (fun r => ⟨r,phase_constants n L r⟩) he ha hD hf

end Ivrii.Formal
