module

public import TwoTermWeylLawLean.Upgrade58.RobinPartition
public import TwoTermWeylLawLean.Upgrade58.RobinScale

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

open Real

theorem low_count (hS : Realization Ω D T S) (c : Cut) (r : ℝ) :
    ((lowSet hS c r).card:ℝ) = count S.μ c 1 r := by
  simp only [lowSet,count,pow_one,mul_one]
  exact congrArg Nat.cast (Set.ncard_eq_toFinset_card _ (hS.finite c r)).symm

theorem mid_count (hS : Realization Ω D T S) (c : Cut) {r u : ℝ}
    (hr : 0 < r) (hu : 0 < u) (I : Finset ℕ)
    (hl : ∀ i ∈ I, i ∉ below S c r) (hh : ∀ i ∈ I, √(S.μ i) - r ≤ u) :
    (I.card:ℝ) ≤ count S.μ .closed 1 (r+u) - count S.μ c 1 r := by
  let J := lowSet hS c r
  have hd : Disjoint I J := Finset.disjoint_left.mpr fun i hi hj =>
    hl i hi ((hS.finite c r).mem_toFinset.mp hj)
  have h : I ∪ J ⊆ lowSet hS .closed (r+u) := by
    intro i hi
    apply (hS.finite .closed _).mem_toFinset.mpr
    change S.μ i ≤ (r+u)^2
    rcases Finset.mem_union.mp hi with hi|hi
    · by_cases h : 0 ≤ S.μ i
      · exact (Real.sq_sqrt h).ge.trans
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [hh i hi]) 2)
      · exact (le_of_not_ge h).trans (sq_nonneg _)
    · exact (in_low hS c r hi).trans (pow_le_pow_left₀ hr.le (by linarith) 2)
  have hc := Finset.card_le_card h
  rw [Finset.card_union_of_disjoint hd] at hc
  rw [← low_count hS,← low_count hS,le_sub_iff_add_le]
  exact_mod_cast hc

theorem nonlow_square (c : Cut) (r : ℝ) {i : ℕ} (hi : i ∉ below S c r) :
    S.μ i = (√(S.μ i))^2 := by
  apply Eq.symm
  apply Real.sq_sqrt
  by_contra! hn
  have hl := hn.trans_le (sq_nonneg r)
  cases c
  · exact hi hl.le
  · exact hi hl

/-- Both low-mode inputs are consequences of two scalar heat traces. -/
theorem heat_inputs (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : U.IsSymmetric) (hR : Realization Ω D U R) (c : Cut)
    {P M : Spectrum d} (hm : BasisFor Ω D (fun _ => -(‖U‖+1)) M)
    (hp : BasisFor Ω D (fun _ => ‖U‖) P) {r A B : ℝ} (hr : 0 < r)
    (hh : let t := (r^2)⁻¹
          Summable (heatTerm M t) ∧ (∑' j, heatTerm M t j) ≤ A * r^d ∧
          (∑' j, heatTerm M t j) - (∑' j, heatTerm P t j) ≤ B * t ^ (1 - (d:ℝ)/2)) :
    ((lowSet hR c r).card:ℝ) ≤ exp 1 * A * r^d ∧
    bandMass hR (lowSet hR c r) ≤ exp 1 * B * r^d := by
  obtain ⟨hz,ha,hb⟩ := hh
  refine ⟨?_,(low_mass hR c r).trans (robin_window hΩ hD ht hR hm hp hr ⟨hz,hb⟩)⟩
  have hM := (constantOp_iff hD _).mpr hm
  have hle (x : SpaceY Ω) : ⟪x,constantOp Ω (-(‖U‖+1)) x⟫.re ≤ ⟪x,U x⟫.re := by
    have h : |⟪x,U x⟫.re| ≤ ‖U‖ * ‖x‖^2 := by
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [sq,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (U.le_opNorm _) (norm_nonneg _)
    rw [constantOp_diag]
    linarith [(abs_le.mp h).1,sq_nonneg ‖x‖]
  obtain ⟨hs,hs'⟩ := heat_order hΩ (constantOp_symm _ _) hM hR hle (by positivity) hz
  rw [mul_assoc]
  exact (heat_card hR c hr hs).trans (mul_le_mul_of_nonneg_left (hs'.trans ha) (exp_pos _).le)

end Weyl.Upgrade58.NonlocalRobinTraceNorm
