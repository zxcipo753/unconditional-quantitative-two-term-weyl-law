module
public import TwoTermWeylLawLean.R9Charge
public import TwoTermWeylLawLean.R8SpatialLittle

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {Ω D : Set (V d)} {T : Operator Ω} {S : Spectrum d}
  {w k : V d → ℝ} {r : ℝ}

def strip (Ω : Set (V d)) (r : ℝ) := {x | sd Ω x ≤ 1/r}

theorem strip_mass (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      ∀ {D : Set (V d)} {S : Spectrum d}, MeasurableSet D →
        Realization Ω D (constantOp Ω 0) S →
        r*(∫ x in strip Ω r, diagonal S .closed r x ∂dx Ω) ≤ C*r^d := by
  obtain ⟨A,B,_,hB,hh⟩ := wavelength hΩ
  let b := Real.exp (-1)
  have hb : 0 < b := Real.exp_pos _
  refine ⟨(B+1)/b^2,by positivity,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0] with t he ht
  obtain ⟨k,hk,_,_,hc,_,_,hm⟩ := he
  intro D S hD hS
  let I := lowSet hS .closed t
  have hv := (constantOp_iff hD 0).mp hS
  have hi (i : ℕ) (_ : i ∈ I) : Integrable (fun x => ‖(S.φ i).f x‖^2)
      ((dx Ω).restrict (strip Ω t)) := (hv.1 i).1.1.1.norm.integrable_sq.restrict
  simp_rw [diagonal_finite .closed t _ (hS.finite .closed t)]
  rw [integral_finsetSum (hS.finite .closed t).toFinset hi,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    mul_assoc,mul_comm _ (b^2),Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (g:=fun i => mass Ω (scaleField k (S.φ i)).f) ?_) ht.le).trans
    ((hm hD hS).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  intro i hI
  have hj := (scale_mem (hv.1 i).1.1.1 hk.continuous hΩ
    ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun _ hx => subset_closure hx)).norm.integrable_sq
  rw [← integral_const_mul]
  refine (integral_mono_ae ((hi i hI).const_mul _) hj.restrict ?_).trans
    (setIntegral_le_integral hj (Eventually.of_forall fun _ => sq_nonneg _))
  have hs : MeasurableSet (strip Ω t) := measurableSet_le (Collar.sd_cont Ω).measurable measurable_const
  filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae (ae_restrict_mem hΩ.2.2.1.measurableSet)]
    with x hx hy
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le (hc x hy hx) _) (sq_nonneg _)

theorem diagonal_int (hS : Realization Ω D T S) (c : Cut) (r : ℝ) :
    Integrable (diagonal S c r) (dx Ω) := by
  simp_rw [show diagonal S c r = fun x => ∑ i ∈ lowSet hS c r, ‖(S.φ i).f x‖^2
    from funext fun x => diagonal_finite c r x (hS.finite c r)]
  exact integrable_finsetSum _ fun i _ => (hS.1 i).1.choose.1.1.norm.integrable_sq

theorem diagonal_le (hS : Realization Ω D T S) (c : Cut) (hr : 0 < r) (x : V d) :
    r^2*diagonal S c r x ≤ density hS (2*r) x := by
  rw [diagonal_finite c r x (hS.finite c r),Finset.mul_sum]
  have hs : lowSet hS c r ⊆ lowSet hS .strict (2*r) := fun i hi =>
    (hS.finite .strict (2*r)).mem_toFinset.mpr (show S.μ i < (2*r)^2 by
      nlinarith [in_low hS c r hi])
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i =>
    ((2*r)^2-S.μ i)*‖(S.φ i).f x‖^2) hs fun i hi _ =>
    mul_nonneg (sub_nonneg.mpr (in_low hS .strict _ hi)) (sq_nonneg _))
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (by nlinarith [in_low hS c r hi]) (sq_nonneg _)

theorem density_le (hD : MeasurableSet D) (hS : Realization Ω D (constantOp Ω 0) S)
    (r : ℝ) (x : V d) : density hS r x ≤ r^2 * diagonal S .closed r x := by
  rw [diagonal_finite .closed r x (hS.finite .closed r),Finset.mul_sum]
  have hs : lowSet hS .strict r ⊆ lowSet hS .closed r :=
    fun i hi => (hS.finite .closed r).mem_toFinset.mpr (in_low hS .strict r hi)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun i => r^2*‖(S.φ i).f x‖^2) hs fun _ _ _ => by positivity)
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (sub_le_self _ (normalized ((constantOp_iff hD 0).mp hS) i).2) (sq_nonneg _)

end Weyl.Riesz
