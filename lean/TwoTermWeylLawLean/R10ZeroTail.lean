module
public import TwoTermWeylLawLean.R10LocalLower
public import TwoTermWeylLawLean.R10GradientCost
public import TwoTermWeylLawLean.R10Excess

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


open Riesz
variable {w : V d → ℝ}

theorem zero_tail (hΩ : Domain Ω) (hD : MeasurableSet D) (h : BasisFor Ω D 0 S)
    (hw : ContDiff ℝ ∞ w) (hz : ∀ y ∈ frontier Ω, w y = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ r : ℝ in atTop,
      (∫ ξ in outside d r, Packets.density h (realCut w) .closed r ξ) ≤ K*r^(d-2) := by
  have hS := (constantOp_iff hD 0).mpr h
  obtain ⟨A,hA,ha⟩ := sup_slope hΩ hw
  obtain ⟨B,hB,hb⟩ := natural_growth hΩ hD hS
  have hg (i) : Essential Ω (frontier Ω) (scaleField w (S.φ i)) := by
    refine ⟨(scaled hΩ hw (h.1 i).1).1,?_⟩
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
    simp [scaleField,hz y hy]
  let v := fun i => liftField hΩ.2.2.1 hΩ.2.2.2.1 (hg i)
  have hv (i) : ⇑(incl Ω (v i)) =ᵐ[dx Ω] (scaleField w (S.φ i)).f :=
    incl_lift _ _ (hg i)
  refine ⟨|a d * dirCost Ω w| + d*A^2*B,by positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with r hh hr
  have hp : 0 < r := by linarith
  have hl := local_lower hΩ hD hS hr hw hz
  have hu := saved_energy hΩ h hw v hv hr
  let I := (finite_below h .closed r).toFinset
  have he : localMean h (realCut w) .closed r ≤
      (∑ i ∈ I, ((r^2+1)*‖incl Ω (v i)‖^2-‖v i‖^2)) + d*A^2*(B*r^d) := by
    have hc : (I.card:ℝ) = count S.μ .closed 1 r := by
      simp only [count,pow_one,mul_one]
      exact congrArg Nat.cast (Set.ncard_eq_toFinset_card _ (finite_below h .closed r)).symm
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc.le.trans hh)
      (by positivity : 0 ≤ d*A^2)))
    rw [mul_comm _ (I.card:ℝ),← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Clamped.mass_eq (hv i),show ‖v i‖^2 = _ from localized_energy hΩ hw (h.1 i)]
    have ht := multiplier_cost hΩ hw ha (h.1 i).1.1.1
    rw [(Riesz.normalized h i).1,mul_one] at ht
    change (r^2-S.μ i)*mass Ω (scaleField w (S.φ i)).f ≤ _
    linarith only [ht]
  apply le_of_mul_le_mul_left _ (show 0 < r^2 by positivity)
  rw [mul_left_comm,← pow_add,show 2+(d-2) = d by have := hΩ.1; omega]
  have ht := mul_le_mul_of_nonneg_right (le_abs_self (a d * dirCost Ω w))
    (show 0 ≤ r^d by positivity)
  change Riesz.bulk d _ r - _ ≤ localMean h (realCut w) .closed r at hl
  linarith only [ht,he,hl,hu]


end Weyl.Fringe
