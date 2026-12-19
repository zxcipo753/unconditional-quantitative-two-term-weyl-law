module
public import TwoTermWeylLawLean.Upgrade58.CountBracket
public import TwoTermWeylLawLean.Upgrade58.CountIncrement
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

/-- A single closed natural-boundary law suffices on this partition. -/
theorem UnitWindow.count_law (hΩ : Domain Ω)
    {hS : Realization Ω D (constantOp Ω 0) S} (hw : UnitWindow hS)
    (hs : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (ht : U.IsSymmetric) (hR : Realization Ω D U R) (c : Cut) :
    mixedRemainder Ω D R c =o[atTop] (fun t : ℝ => t^(d-1)) := by
  obtain ⟨B,_,hb⟩ := hw.bracket hΩ ht hR
  let u := fun r : ℝ => (√r)⁻¹
  have hu : Tendsto u atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop
  have hu' : Tendsto (fun r => -u r) atTop (𝓝 0) := by simpa using hu.neg
  have hp := (count_increment hu hΩ.1 hs hs).add (hu.const_mul B)
  have hm := (count_increment hu' hΩ.1 hs hs).sub (hu.const_mul B)
  simp only [mul_zero,add_zero,sub_zero] at hp hm
  have hen : Tendsto (fun r : ℝ => (count R.μ c 1 r - count S.μ .closed 1 r) / r^(d-1))
      atTop (𝓝 0) := by
    have hl : ∀ᶠ r : ℝ in atTop,
        (count S.μ .closed 1 (r + -u r) - count S.μ .closed 1 r) / r^(d-1) - B*u r ≤
          (count R.μ c 1 r - count S.μ .closed 1 r) / r^(d-1) ∧
        (count R.μ c 1 r - count S.μ .closed 1 r) / r^(d-1) ≤
          (count S.μ .closed 1 (r+u r) - count S.μ .closed 1 r) / r^(d-1) + B*u r := by
      filter_upwards [hb,eventually_ge_atTop 1] with r h hr
      have hr' : 0 < r := by linarith
      have hu₁ : 0 < u r := by unfold u; positivity
      have hu₂ : u r ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.mpr hr)
      obtain ⟨h₁,h₂⟩ := h (u r) hu₁ hu₂ c
      have hk : u r * (r * u r) = 1 := by
        unfold u
        have he := Real.sq_sqrt hr'.le
        field_simp
        exact he.symm
      have aux (z : ℝ) (hz : r*u r*z ≤ B*r^(d-1)) : z / r^(d-1) ≤ B*u r := by
        apply (div_le_iff₀ (by positivity)).mpr
        have h' := mul_le_mul_of_nonneg_left hz hu₁.le
        rw [← mul_assoc,hk,one_mul] at h'
        linarith
      rw [← sub_eq_add_neg]
      have h₁ := aux _ h₁
      have h₂ := aux _ h₂
      simp only [sub_div] at h₁ h₂ ⊢
      constructor <;> linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hp
      (hl.mono fun _ h => h.1) (hl.mono fun _ h => h.2)
  apply (isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact fun h => False.elim ((show r^(d-1) ≠ 0 by positivity) h))).mpr
  have hsum := hen.add hs.tendsto_div_nhds_zero
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun r => ?_)
  simp only [mixedRemainder,← add_div]
  congr 1
  ring

end Weyl.Upgrade58.NonlocalRobinTraceNorm
