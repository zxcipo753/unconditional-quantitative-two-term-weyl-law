module

public import TwoTermWeylLawLean.Upgrade58.CountIncrement
public import TwoTermWeylLawLean.Upgrade58.ScalarTransfer

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

open Real Asymptotics

/-- Only heat and boundary estimates for constant scalar coefficients. -/
def ScalarWindows (hS : Realization Ω D (constantOp Ω 0) S) (M P : Spectrum d) : Prop :=
  ∃ A B F : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ F ∧ ∀ᶠ r : ℝ in atTop,
    (let t := (r^2)⁻¹
     Summable (heatTerm M t) ∧ (∑' j, heatTerm M t j) ≤ A * r^d ∧
     (∑' j, heatTerm M t j) - (∑' j, heatTerm P t j) ≤ B * t ^ (1 - (d:ℝ)/2)) ∧
    ∀ v : ℝ, 0 < v → v ≤ r → ∀ I : Finset ℕ,
      (∀ i ∈ I, r + v ≤ √(S.μ i) ∧ √(S.μ i) ≤ r + 2*v) →
      bandMass hS I ≤ F * (1+v) * r^(d-1)

/-- A common vanishing error works for the full projection difference
and uniformly for the unit ball of spatial multipliers. -/
theorem vanishing_transfer (hΩ : Domain Ω) (hd : Partition Ω D) (he : LocalE Ω)
    (ht : U.IsSymmetric) (hR : Realization Ω D U R)
    (hS : Realization Ω D (constantOp Ω 0) S) {P M : Spectrum d}
    (hm : BasisFor Ω D (fun _ => -(‖U‖+1)) M)
    (hp : BasisFor Ω D (fun _ => ‖U‖) P)
    (hw : ScalarWindows hS M P) (c : Cut) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ r : ℝ in atTop,
      let K := joint hS hR c r
      let h₀ : range (lowVectors hS c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inl h)
      let h₁ : range (lowVectors hR c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inr h)
      traceNorm (projector (inside h₁) - projector (inside h₀)) ≤ e r * r^(d-1) ∧
        ∀ ψ : Func d, MemLp ψ ⊤ (dx Ω) →
          ‖(∫ y, ψ y * (diagonal R c r y : ℂ) ∂dx Ω) -
            (∫ y, ψ y * (diagonal S c r y : ℂ) ∂dx Ω)‖ ≤
              lpNorm ψ ⊤ (dx Ω) * (e r * r^(d-1)) := by
  have hD := hd.2.1.measurableSet
  have law (a : ℝ) (X : Spectrum d) (hx : Realization Ω D (constantOp Ω a) X) :=
    (mixed_count hΩ he hd (constantOp_symm Ω a)).2 X hx
  have hM := law _ M ((constantOp_iff hD _).mpr hm)
  have hP := law _ P ((constantOp_iff hD _).mpr hp)
  have h₀ := law _ S hS
  let u := fun r : ℝ => 1 / log r
  have hu : Tendsto u atTop (𝓝 0) := by
    simp only [u,one_div]
    exact tendsto_inv_atTop_zero.comp tendsto_log_atTop
  let g := fun r => (count M.μ c 1 r - count P.μ c 1 r) / r^(d-1)
  let b := fun r => (count S.μ .closed 1 (r+u r) - count S.μ c 1 r) / r^(d-1)
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [add_zero] using count_increment (u := fun _ => 0)
      tendsto_const_nhds hΩ.1 (hP c) (hM c)
  have hb : Tendsto b atTop (𝓝 0) := count_increment hu hΩ.1 (h₀ c) (h₀ .closed)
  obtain ⟨A,B,F,hA,hB,hF,hw⟩ := hw
  obtain ⟨C,hC⟩ := scalar_transfer hΩ hD ht hR hS hm hp hA hB hF 1 1
  let E := fun r => u r + |g r| + |b r|
  refine ⟨fun r => C * E r,?_,?_⟩
  · simpa only [abs_zero,add_zero,mul_zero] using ((hu.add hg.abs).add hb.abs).const_mul C
  filter_upwards [hw,eventually_ge_atTop (exp 1)] with r hw' hr
  have hr' := (exp_pos 1).trans_le hr
  have hpos : 0 < u r := one_div_pos.mpr (log_pos ((one_lt_exp_iff.mpr zero_lt_one).trans_le hr))
  have h₁ : g r ≤ E r := by unfold E; linarith [le_abs_self (g r),abs_nonneg (b r)]
  have h₂ : b r ≤ E r := by unfold E; linarith [le_abs_self (b r),abs_nonneg (g r)]
  have hv : u r ≤ E r := by unfold E; linarith [abs_nonneg (g r),abs_nonneg (b r)]
  have h₃ := (div_le_iff₀ (by positivity : 0 < r^(d-1))).mp h₁
  have h₄ := (div_le_iff₀ (by positivity : 0 < r^(d-1))).mp h₂
  rw [show C * E r * r^(d-1) = C * r^(d-1) * E r by ring]
  apply hC c hr hv hw'.1 _ _ hw'.2
  · rw [one_mul,mul_comm]; exact h₃
  · rw [one_mul,mul_comm]; exact h₄

end Weyl.Upgrade58.NonlocalRobinTraceNorm
