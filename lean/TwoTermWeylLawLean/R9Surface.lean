module
public import TwoTermWeylLawLean.R9Upper
public import TwoTermWeylLawLean.R9Lower

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {T : Operator Ω} {S : Spectrum d}
  {w k : V d → ℝ} {r : ℝ}

/-- Surface order on the entire domain, uniformly over all measurable mixed partitions. -/
theorem mixed_surface (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop,
      ∀ {D : Set (V d)} {S : Spectrum d}, MeasurableSet D →
      ∀ hS : Realization Ω D (constantOp Ω 0) S,
      |total hS r - bulk d (vol Ω) r| ≤ C*r^(d+1) := by
  obtain ⟨A,B,hA,hB,ht⟩ := wavelength hΩ
  obtain ⟨L,hL,hs⟩ := screens Ω
  have ha := coefficient_pos d
  let b := 2/((d:ℝ)+2)*a d
  have hb : 0 < b := by unfold b; positivity
  refine ⟨(4+d*L^2)*B + (b*4+a d*d*L^2)*A,by positivity,?_⟩
  filter_upwards [ht,eventually_ge_atTop 1] with r h hr
  have hp := lt_of_lt_of_le zero_lt_one hr
  obtain ⟨k,hk,hn,hz,_,hi,hk',hm⟩ := h
  obtain ⟨w,hw⟩ := hs r k hp hk hn hz hk'
  intro D S hD hS
  rw [abs_sub_le_iff,add_mul]
  constructor
  · refine (sub_le_iff_le_add'.mpr (mixed_upper hΩ hD hS hr hk.continuous hw)).trans
      (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    refine le_trans (b:=(4+d*L^2)*r*(r*∑ i ∈ lowSet hS .closed r,
      mass Ω (scaleField k (S.φ i)).f)) (le_of_eq (by ring)) ?_
    refine (mul_le_mul_of_nonneg_left (hm hD hS) (by positivity)).trans_eq ?_
    rw [pow_succ]
    ring
  · obtain ⟨_,hm',hc⟩ := charge_one hΩ hk.continuous hw
    have hh := mixed_lower hΩ hD hS hr hk.continuous hw
    have hu := mul_le_mul_of_nonneg_left (hm'.trans (mul_le_mul_of_nonneg_left hi
      (by norm_num : (0:ℝ) ≤ 4))) (show 0 ≤ b*r^(d+2) by positivity)
    have he : dirCost Ω w ≤ d*(L*r)^2*(A/r) :=
      hc.trans (mul_le_mul_of_nonneg_left hi (by positivity))
    have hj := mul_le_mul_of_nonneg_left he (show 0 ≤ a d * r^d by positivity)
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hf : (b*4+a d*d*L^2)*A*r^(d+1) =
        b*r^(d+2)*(4*(A/r)) + a d*r^d*(d*(L*r)^2*(A/r)) := by
      rw [pow_succ,pow_succ,pow_succ]
      field_simp
      ring
    rw [hf]
    unfold bulk at hh ⊢
    unfold b at hu ⊢
    linarith only [hu,hj,hh]

/-- Every fixed bounded symmetric boundary operator preserves the surface-order bound. -/
theorem operator_surface (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (hS : Realization Ω D T S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, |total hS r - bulk d (vol Ω) r| ≤ C*r^(d+1) := by
  obtain ⟨R,hR⟩ := realization hΩ D (constantOp_symm Ω 0)
  obtain ⟨B,hB,h⟩ := mixed_surface hΩ
  obtain ⟨C,hC,h'⟩ := total_stability hΩ hD (constantOp_symm _ _) ht hR hS
  refine ⟨C*‖constantOp Ω 0-T‖+B,by positivity,?_⟩
  filter_upwards [h,h',eventually_ge_atTop 1] with r hr hr' hp
  rw [add_mul]
  refine (abs_sub_le _ (total hR r) _).trans (add_le_add (hr'.trans ?_) (hr hD hR))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (Nat.le_succ d)) (by positivity)

end Weyl.Riesz
