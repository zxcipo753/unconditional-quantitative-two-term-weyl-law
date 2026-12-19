module
public import TwoTermWeylLawLean.R9Strip

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {Ω D : Set (V d)} {T : Operator Ω} {S : Spectrum d}
  {w k : V d → ℝ} {r : ℝ}

/-- The same wavelength strip bound survives a fixed symmetric boundary perturbation.
The strip shrinks with the frequency, for either endpoint convention. -/
theorem operator_strip (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (hS : Realization Ω D T S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ c : Cut,
      (∫ x in strip Ω (2*r), diagonal S c r x ∂dx Ω) ≤ C*r^(d-1) := by
  obtain ⟨R,hR⟩ := realization hΩ D (constantOp_symm Ω 0)
  obtain ⟨B,hB,hb⟩ := strip_mass hΩ
  have hd := hΩ.1
  have h := isLittleO_iff.mp (spatial_little hΩ hD (constantOp_symm _ _) ht hR hS) one_pos
  have hf : Tendsto (fun r : ℝ => 2*r) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  refine ⟨(B+1)*2^(d+1),by positivity,?_⟩
  filter_upwards [hf.eventually hb,hf.eventually h,eventually_gt_atTop 0] with r hr he hp
  intro c
  let E := strip Ω (2*r)
  let f := fun x => |density hS (2*r) x - density hR (2*r) x|
  have hi : Integrable f (dx Ω) := ((density_int hS _).sub (density_int hR _)).abs
  have hj := (diagonal_int hR .closed (2*r)).const_mul ((2*r)^2)
  change ‖∫ x, f x ∂dx Ω‖ ≤ 1*‖(2*r)^(d+1)‖ at he
  rw [one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (2*r)^(d+1)),
    Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at he
  apply le_of_mul_le_mul_left _ (show 0 < r^2 by positivity)
  rw [← integral_const_mul]
  refine (integral_mono (((diagonal_int hS c r).const_mul _).restrict)
    (hj.add hi).restrict (fun x => (diagonal_le hS c hp x).trans ?_)).trans ?_
  · change density hS (2*r) x ≤ (2*r)^2 * diagonal R .closed (2*r) x + f x
    unfold f
    linarith only [density_le hD hR (2*r) x,le_abs_self (density hS (2*r) x - density hR (2*r) x)]
  simp only [Pi.add_apply]
  rw [integral_add hj.restrict hi.restrict,integral_const_mul]
  have hh : (2*r)^2 * (∫ x in E, diagonal R .closed (2*r) x ∂dx Ω) ≤ B*(2*r)^(d+1) := by
    rw [sq,mul_assoc (2*r) (2*r)]
    refine (mul_le_mul_of_nonneg_left (hr hD hR) (show 0 ≤ 2*r by positivity)).trans_eq ?_
    rw [pow_succ]
    ring
  refine (add_le_add hh ((setIntegral_le_integral hi
    (Eventually.of_forall fun _ => abs_nonneg _)).trans he)).trans_eq ?_
  rw [mul_pow,show d+1=d-1+2 by omega,pow_add r]
  ring

end Weyl.Riesz
