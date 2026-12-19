module
public import TwoTermWeylLawLean.Upgrade58.InteriorCount
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


def traceClose (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (c : Cut) (r ε : ℝ) : Prop :=
  let K := joint hS hR c r
  let h₀ : range (lowVectors hS c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inl h)
  let h₁ : range (lowVectors hR c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inr h)
  traceNorm (projector (inside h₁) - projector (inside h₀)) ≤ ε*r^(d-1)

set_option maxHeartbeats 900000 in
theorem zone_projection (hΩ : Domain Ω) (hS : Realization Ω D T S)
    (hR : Realization Ω D U R) (c : Cut) {r η C : ℝ}
    (hr : exp 1 ≤ r) (hC : 0 ≤ C) (he : 4*C*(1/log r) ≤ η)
    (f : ℕ → ℕ) (hf : ∀ j, (f ⁻¹' {j}).Finite) (hl : f ⁻¹' {0} = below S c r)
    (hc : |count R.μ c 1 r - count S.μ c 1 r| ≤ η*r^(d-1))
    (hm : ((hf 1).toFinset.card : ℝ) ≤ η*r^(d-1))
    (hn : ∀ i ∈ ({2,3} : Finset ℕ), traceNorm (Compression.block
      (bandVectors hS (hf i).toFinset) (bandVectors hR (lowSet hR c r))) ≤ η*r^(d-1))
    (hfar : ∀ j : ℕ, traceNorm (Compression.block
      (bandVectors hS (hf (j+4)).toFinset) (bandVectors hR (lowSet hR c r))) ≤
        C * r^(d:ℝ) * ((2:ℝ)^j*r)^(-(3:ℝ)/2)) :
    traceClose hS hR c r (8*η) := by
  unfold traceClose
  intro K h₀ h₁
  let E := 1/log r
  have hr' : 0 < r := (exp_pos _).trans_le hr
  have hE : 0 < E := one_div_pos.mpr (log_pos ((one_lt_exp_iff.mpr one_pos).trans_le hr))
  let B := fun j => finiteBand K hS (hf j).toFinset
  let M := B 1 + (B 2 + B 3)
  have hP := projector_orth (inside_orth h₀)
  have hQ := projector_orth (inside_orth h₁)
  have hscale (z : ℝ) : z/E*r^(d-1)*E = z*r^(d-1) := by field_simp
  refine le_trans (countable_projector_bound hΩ.1 hr (E := E) le_rfl (M := M) hP hQ
    (fun _ : Fin 0 => 0) (fun j => B (j+4)) ?_ (C₂ := 0) le_rfl hC
    (C₀ := η/E) (C₁ := (3*η)/E) ?_ ?_ (fun i => Fin.elim0 i)
    (fun j => (band_cross hS _ h₁).trans (hfar j))) ?_
  · intro x
    have h := far_expansion h₀ f hf hl 2 (projector (inside h₁) x)
    change HasSum (fun j : ℕ => B (j+4) (projector (inside h₁) x))
      (((LinearMap.id : K →ₗ[ℂ] K) - projector (inside h₀) - B 1 - ∑ i : Fin 2, B (i.val+2))
        (projector (inside h₁) x)) at h
    rw [Fin.sum_univ_two] at h
    simp only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
    rw [show (LinearMap.id : K →ₗ[ℂ] K) - projector (inside h₀) - M =
      (LinearMap.id : K →ₗ[ℂ] K) - projector (inside h₀) - B 1 - (B 2 + B 3) by unfold M; abel]
    exact h
  · rwa [inside_rank h₁,inside_rank h₀,hscale]
  · rw [hscale]
    unfold M
    rw [LinearMap.add_comp,LinearMap.add_comp]
    refine (traceNorm_add_le _ _).trans ((add_le_add ((band_rank_bound hS _ hQ).trans hm)
      ((traceNorm_add_le _ _).trans (add_le_add ((band_cross hS _ h₁).trans (hn 2 (by simp)))
        ((band_cross hS _ h₁).trans (hn 3 (by simp)))))).trans_eq ?_)
    ring
  · rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    change 4*C*E ≤ η at he
    have h₀' : η/E*E = η := div_mul_cancel₀ _ hE.ne'
    have h₁' : 3*η/E*E = 3*η := div_mul_cancel₀ _ hE.ne'
    linarith

end Weyl.Upgrade58.NonlocalRobinTraceNorm

