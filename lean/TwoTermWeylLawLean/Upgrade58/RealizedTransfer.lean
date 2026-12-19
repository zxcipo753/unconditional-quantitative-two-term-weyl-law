module

public import TwoTermWeylLawLean.Upgrade58.CrossCompression

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

/-- Equation (13.4) for genuine spectral subspaces, given rank and
separated-band estimates. The reference partition may be unsorted.
Index 0 denotes the low modes, 1 the middle band, and 2 through k+1
the near bands. The remaining countably many bands are far. -/
theorem realized_transfer (hΩ : Domain Ω)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R) (c : Cut)
    {r E : ℝ} (hr : Real.exp 1 ≤ r) (hE : 1 / Real.log r ≤ E)
    (f : ℕ → ℕ) (hf : ∀ j, (f ⁻¹' {j}).Finite) (hl : f ⁻¹' {0} = below S c r)
    (k : ℕ) {C₀ C₁ C₂ C₃ : ℝ} (hc₂ : 0 ≤ C₂) (hc₃ : 0 ≤ C₃)
    (hcount : |count R.μ c 1 r - count S.μ c 1 r| ≤ C₀ * r ^ (d - 1) * E)
    (hm : ((hf 1).toFinset.card : ℝ) ≤ C₁ * r ^ (d - 1) * E)
    (hn : ∀ j : Fin k, traceNorm (Compression.block
      (bandVectors hS (hf (j.val+2)).toFinset) (bandVectors hR (lowSet hR c r))) ≤
        C₂ * Real.sqrt (1 + (2 : ℝ) ^ j.val * (1 / Real.log r)) *
          r ^ ((d : ℝ) - 3 / 2) / ((2 : ℝ) ^ j.val * (1 / Real.log r)))
    (hfar : ∀ j : ℕ, traceNorm (Compression.block
      (bandVectors hS (hf (j+k+2)).toFinset) (bandVectors hR (lowSet hR c r))) ≤
        C₃ * r ^ (d : ℝ) * ((2 : ℝ) ^ j * r) ^ (-(3 : ℝ) / 2)) :
    let K := joint hS hR c r
    let h₀ : range (lowVectors hS c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inl h)
    let h₁ : range (lowVectors hR c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inr h)
    let L := (C₀ + 2*C₁ + 224*C₂ + 4*C₃) * r^(d-1) * E
    traceNorm (projector (inside h₁) - projector (inside h₀)) ≤ L ∧
      ∀ ψ : Func d, MemLp ψ ⊤ (dx Ω) →
        ‖(∫ y, ψ y * (diagonal R c r y : ℂ) ∂dx Ω) -
          (∫ y, ψ y * (diagonal S c r y : ℂ) ∂dx Ω)‖ ≤ lpNorm ψ ⊤ (dx Ω) * L := by
  intro K h₀ h₁ L
  let B := fun j => finiteBand K hS (hf j).toFinset
  have hP := projector_orth (inside_orth h₀)
  have hQ := projector_orth (inside_orth h₁)
  have htr : traceNorm (projector (inside h₁) - projector (inside h₀)) ≤ L := by
    refine countable_projector_bound hΩ.1 hr hE (M := B 1) hP hQ
      (fun j : Fin k => B (j.val+2)) (fun j : ℕ => B (j+k+2))
      (fun _ => far_expansion h₀ f hf hl k _) hc₂ hc₃ ?_
      ((band_rank_bound hS _ hQ).trans hm) (fun j => (band_cross hS _ h₁).trans (hn j))
      (fun j => (band_cross hS _ h₁).trans (hfar j))
    rwa [inside_rank h₀,inside_rank h₁]
  exact ⟨htr,fun _ hψ => (weighted_difference hψ h₀ h₁).trans
    (mul_le_mul_of_nonneg_left htr lpNorm_nonneg)⟩

end Weyl.Upgrade58.NonlocalRobinTraceNorm
