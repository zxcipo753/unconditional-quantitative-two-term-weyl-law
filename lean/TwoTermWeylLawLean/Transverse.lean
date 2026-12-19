module

public import TwoTermWeylLawLean.Reflection

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Variation

variable {d : ℕ} {Ω : Set (V d)}

theorem normal_C1 (hΩ : Domain Ω) {x : V d} (hx : x ∈ frontier Ω) :
    ContDiffAt ℝ 1 (normal Ω) x := by
  let T : StrongDual ℝ (V d) →L[ℝ] V d :=
    (InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (sd Ω)) x :=
    (hΩ.2.2.2.2 x hx).fderiv_right (by simp)
  exact (T.contDiff.contDiffAt.comp x hd).neg

theorem scalar_invertible (D : ℝ →L[ℝ] ℝ) (h : D 1 ≠ 0) : D.IsInvertible := by
  have he (x : ℝ) : D x = x * D 1 := by
    simpa using D.map_smul x (1 : ℝ)
  have hin : Function.Injective D := fun x y hxy =>
    mul_right_cancel₀ h ((he x).symm.trans (hxy.trans (he y)))
  have hout : Function.Surjective D := fun y =>
    ⟨y / D 1, (he _).trans (div_mul_cancel₀ y h)⟩
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hin)
    (LinearMap.range_eq_top.mpr hout),rfl⟩

theorem normal_eval (Ω : Set (V d)) (x w : V d) :
    ⟪normal Ω x,w⟫ = -fderiv ℝ (sd Ω) x w := by
  rw [normal,inner_neg_left,inner_gradient_left]

/-- The local intersection time is uniquely determined among nearby
roots. Other roots on the same line need not be excluded. -/
theorem implicit_hit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hΩ : Domain Ω) {P U : E → V d} {p : E} {s : ℝ}
    (hp : ContDiffAt ℝ 1 P p) (hu : ContDiffAt ℝ 1 U p)
    (hy : P p + s • U p ∈ frontier Ω)
    (ha : ⟪U p,normal Ω (P p + s • U p)⟫ ≠ 0) :
    ∃ l : E → ℝ, ContDiffAt ℝ 1 l p ∧ l p = s ∧
      ∀ᶠ z : E × ℝ in 𝓝 (p,s), sd Ω (P z.1 + z.2 • U z.1) = 0 ↔ l z.1 = z.2 := by
  let Y : E × ℝ → V d := fun z => P z.1 + z.2 • U z.1
  let f := sd Ω ∘ Y
  have hd : ContDiffAt ℝ 1 (sd Ω) (Y (p,s)) :=
    (hΩ.2.2.2.2 _ hy).of_le (by simp)
  have hY : ContDiffAt ℝ 1 Y (p,s) :=
    (hp.comp (p,s) contDiffAt_fst).add
      (contDiffAt_snd.smul (hu.comp (p,s) contDiffAt_fst))
  have hf : ContDiffAt ℝ 1 f (p,s) := hd.comp _ hY
  have h₁ : HasFDerivAt (fun t : ℝ => P p + t • U p)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (U p)) s :=
    ((hasFDerivAt_id s).smul_const (U p)).const_add (P p)
  have h₂ := (hd.differentiableAt one_ne_zero).hasFDerivAt.comp s h₁
  have he := ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp s
    (hasFDerivAt_prodMk_right p s)).unique h₂
  have hi : (fderiv ℝ f (p,s) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply scalar_invertible
    rw [he]
    rw [real_inner_comm,normal_eval,neg_ne_zero] at ha
    simpa [Y] using ha
  refine ⟨hf.implicitFunction one_ne_zero hi,hf.contDiffAt_implicitFunction one_ne_zero hi,
    hf.implicitFunction_apply_self one_ne_zero hi,?_⟩
  have hz : f (p,s) = 0 := sd_boundary hy
  filter_upwards [hf.eventually_apply_eq_iff_implicitFunction one_ne_zero hi] with z hz'
  rw [hz] at hz'
  exact hz'

end Variation
end Weyl
