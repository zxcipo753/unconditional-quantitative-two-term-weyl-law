module

public import TwoTermWeylLawLean.SwitchDet

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {l : Phase d → ℝ} {p : Phase d}

def point (l : Phase d → ℝ) (p : Phase d) := p.1 + l p • p.2
def spin (Ω : Set (V d)) (l : Phase d → ℝ) (p : Phase d) :=
  reflect (normal Ω (point l p)) p.2
def changeLine (Ω : Set (V d)) (l : Phase d → ℝ) (p : Phase d) : Phase d :=
  (point l p - l p • spin Ω l p,spin Ω l p)

theorem point_differential (hl : DifferentiableAt ℝ l p) :
    DifferentiableAt ℝ (point l) p ∧ ∀ z : Phase d,
      fderiv ℝ (point l) p z = (shift (l p) z).1 + fderiv ℝ l p z • p.2 := by
  have hx : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ (V d) (V d)) p := hasFDerivAt_fst
  have hp := hx.add (hl.hasFDerivAt.smul hasFDerivAt_snd)
  refine ⟨hp.differentiableAt,fun z => ?_⟩
  change fderiv ℝ (Prod.fst + l • Prod.snd) p z = _
  rw [hp.fderiv,shift_eval,add_assoc]
  rfl

theorem spin_differential (hΩ : Domain Ω)
    (hl : DifferentiableAt ℝ l p) (hy : point l p ∈ frontier Ω) :
    DifferentiableAt ℝ (spin Ω l) p ∧
      ∀ z, fderiv ℝ (point l) p z = 0 →
        fderiv ℝ (spin Ω l) p z = reflect (normal Ω (point l p)) z.2 := by
  let N := normal Ω ∘ point l
  let r := fun x : Phase d => 2 * ⟪x.2,N x⟫
  have dy := (point_differential hl).1.hasFDerivAt
  have dn := ((Variation.normal_C1 hΩ hy).differentiableAt one_ne_zero).hasFDerivAt.comp p dy
  have dv : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ (V d) (V d)) p :=
    hasFDerivAt_snd
  have dr := (dv.inner ℝ dn).const_mul 2
  have du := dv.sub (dr.smul dn)
  refine ⟨du.differentiableAt,fun z hz => ?_⟩
  change fderiv ℝ (Prod.snd - r • N) p z = _
  unfold r N
  rw [du.fderiv]
  let n := normal Ω (point l p)
  let m := fderiv ℝ (normal Ω) (point l p) (fderiv ℝ (point l) p z)
  change z.2 - ((2 * ⟪p.2,n⟫) • m + (2 * (⟪p.2,m⟫ + ⟪z.2,n⟫)) • n) = _
  have hm : m = 0 := by simp [m,hz]
  rw [hm,smul_zero,inner_zero_right,zero_add,zero_add]
  rfl

theorem change_differential (hΩ : Domain Ω) (hl : DifferentiableAt ℝ l p)
    (hy : point l p ∈ frontier Ω) :
    DifferentiableAt ℝ (changeLine Ω l) p ∧ ∀ z,
      fderiv ℝ (changeLine Ω l) p z =
      (fderiv ℝ (point l) p z - (l p • fderiv ℝ (spin Ω l) p z +
        fderiv ℝ l p z • spin Ω l p), fderiv ℝ (spin Ω l) p z) := by
  have dy := (point_differential hl).1.hasFDerivAt
  have du := (spin_differential hΩ hl hy).1.hasFDerivAt
  have hf := (dy.sub (hl.hasFDerivAt.smul du)).prodMk du
  exact ⟨hf.differentiableAt,fun z => DFunLike.congr_fun hf.fderiv z⟩

/-- Jacobian of the reflected free line at a transverse impact. -/
theorem change_det (hΩ : Domain Ω) (hl : DifferentiableAt ℝ l p)
    (hy : point l p ∈ frontier Ω)
    (ha : ⟪p.2,normal Ω (point l p)⟫ ≠ 0)
    (he : ∀ᶠ q in 𝓝 p, sd Ω (point l q) = 0) :
    |(fderiv ℝ (changeLine Ω l) p).det| = 1 := by
  have hd := ((hΩ.2.2.2.2 _ hy).differentiableAt (by simp)).hasFDerivAt.comp p
    (point_differential hl).1.hasFDerivAt
  have hz := hd.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).congr_of_eventuallyEq he)
  let n := normal Ω (point l p)
  have htime (z : Phase d) :
      fderiv ℝ l p z * ⟪p.2,n⟫ = -⟪(shift (l p) z).1,n⟫ := by
    have ht : ⟪fderiv ℝ (point l) p z,n⟫ = 0 := by
      rw [real_inner_comm,Variation.normal_eval,neg_eq_zero]
      exact DFunLike.congr_fun hz z
    rw [(point_differential hl).2,inner_add_left,real_inner_smul_left] at ht
    linarith
  apply switch_abs_det (normal_self hΩ hy) (l p)
  · intro z
    rw [(change_differential hΩ hl hy).2,shift_eval,(point_differential hl).2]
    let a := fderiv ℝ l p z
    let w := (shift (l p) z).1
    let b := l p • fderiv ℝ (spin Ω l) p z
    change (w + a • p.2 - (b + a • (p.2 - (2 * ⟪p.2,n⟫) • n))) + b =
      w - (2 * ⟪w,n⟫) • n
    have hc : a * (2 * ⟪p.2,n⟫) = -(2 * ⟪w,n⟫) := by
      change a * (2 * ⟪p.2,n⟫) = -(2 * ⟪(shift (l p) z).1,n⟫)
      rw [mul_left_comm,htime z,mul_neg]
    rw [smul_sub,smul_smul,hc,neg_smul]
    abel
  · intro w
    let z : Phase d := shift (-l p) (0,w)
    have hw : (shift (l p) z).1 = 0 := by simp [z,shift_eval]
    have ht := htime z
    rw [hw,inner_zero_left,neg_zero] at ht
    have ht₀ := (mul_eq_zero.mp ht).resolve_right ha
    have hY : fderiv ℝ (point l) p z = 0 := by rw [(point_differential hl).2,hw,ht₀]; simp
    rw [(change_differential hΩ hl hy).2]
    exact (spin_differential hΩ hl hy).2 z hY

end Impact
end Weyl
