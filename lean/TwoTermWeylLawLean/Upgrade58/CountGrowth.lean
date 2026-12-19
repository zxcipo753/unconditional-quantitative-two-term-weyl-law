module
public import TwoTermWeylLawLean.Upgrade58.NaturalGrowth
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem count_growth (hΩ : Domain Ω) (hD : MeasurableSet D) (ht : U.IsSymmetric)
    (hR : Realization Ω D U R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ r : ℝ in atTop, ∀ c : Cut, count R.μ c 1 r ≤ B*r^d := by
  obtain ⟨S,hS⟩ := realization hΩ D (constantOp_symm Ω 0)
  obtain ⟨A,hA,ha⟩ := natural_growth hΩ hD hS
  obtain ⟨K,hK,hk⟩ := natural_mass hΩ hD hS
  obtain ⟨z,hz,h⟩ := shell_bracket hΩ ht hS hR
  refine ⟨A*2^d+2*‖U‖*(K*2^d),by positivity,?_⟩
  filter_upwards [h,(tendsto_atTop_add_const_right atTop 1 tendsto_id).eventually ha,
    (tendsto_atTop_add_const_right atTop z tendsto_id).eventually hk,
    eventually_ge_atTop z,eventually_ge_atTop 1] with r hr ha' hk' hz' hp
  intro c
  obtain ⟨I,hi,hb⟩ := hr
  have hr' : 0 < r := by linarith
  have aux {x B : ℝ} (hx : 0 < x) (hx' : x ≤ r) (hB : 0 ≤ B) :
      B*(r+x)^d ≤ B*2^d*r^d := by
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hB
  have h₁ := ha'.trans (aux zero_lt_one hp hA)
  have h₂ : bandMass hS I ≤ K*2^d*r^d := by
    have hs : I ⊆ lowSet hS .closed (r+z) := fun i hii =>
      (hS.finite .closed _).mem_toFinset.mpr (hi i hii).2
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
      (hk'.trans (aux hz hz' hK))
  have he := (hb 1 one_pos le_rfl c).1.trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*‖U‖))
  rw [mul_one] at he
  rw [add_mul]
  refine le_trans (b := count S.μ .closed 1 (r+1) + 2*‖U‖*(K*2^d)*r^d) ?_
    (add_le_add h₁ le_rfl)
  have h₃ := mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ 2*‖U‖*(K*2^d)*r^d)
  apply le_of_mul_le_mul_left _ hr'
  linarith only [he,h₃]

end Weyl.Upgrade58.NonlocalRobinTraceNorm

