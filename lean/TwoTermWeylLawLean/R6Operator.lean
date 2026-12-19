module
public import TwoTermWeylLawLean.R6Pointwise
public import TwoTermWeylLawLean.Upgrade58.CountGrowth

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows
variable {U : Operator Ω} {R : Spectrum d}

theorem operator_count (hΩ : Domain Ω) (hD : MeasurableSet D) (ht : U.IsSymmetric)
    (hR : Realization Ω D U R) (c : Cut) :
    Tendsto (fun r => count R.μ c 1 r / r^d) atTop (𝓝 (a d * vol Ω)) := by
  obtain ⟨S,hS⟩ := realization hΩ D (constantOp_symm Ω 0)
  have hl := natural_count_limit hΩ hD ((constantOp_iff hD 0).mp hS)
  obtain ⟨K,hK,hk⟩ := natural_mass hΩ hD hS
  obtain ⟨z,hz,h⟩ := shell_bracket hΩ ht hS hR
  let B := 2*‖U‖*(K*2^d)
  have hzero : Tendsto (fun r : ℝ => B/r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h₁ := (translated hl (-1)).sub hzero
  have h₂ := (translated hl 1).add hzero
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  suffices ∀ᶠ r : ℝ in atTop,
      count S.μ .closed 1 (r + -1)/r^d - B/r ≤ count R.μ c 1 r / r^d ∧
      count R.μ c 1 r / r^d ≤ count S.μ .closed 1 (r+1)/r^d + B/r from
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ (this.mono fun _ => And.left)
      (this.mono fun _ => And.right)
  filter_upwards [h,(tendsto_atTop_add_const_right atTop z tendsto_id).eventually hk,
    eventually_ge_atTop z] with r hr hk' hz'
  simp only [id_eq] at hk'
  obtain ⟨I,hi,hb⟩ := hr
  have hp := hz.trans_le hz'
  have hm : bandMass hS I ≤ K*2^d*r^d := by
    have hs : I ⊆ lowSet hS .closed (r+z) := fun i hii =>
      (hS.finite .closed _).mem_toFinset.mpr (hi i hii).2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
      (hk'.trans ?_)
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hK
  have he := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*‖U‖)
  rw [← mul_assoc] at he
  obtain ⟨hu,hd⟩ := hb 1 one_pos le_rfl c
  have hu' := hu.trans he
  have hd' := hd.trans he
  dsimp only [B]
  constructor
  · rw [← sub_eq_add_neg]
    field_simp
    linarith only [hd']
  field_simp
  linarith only [hu']

end Weyl.Packets
