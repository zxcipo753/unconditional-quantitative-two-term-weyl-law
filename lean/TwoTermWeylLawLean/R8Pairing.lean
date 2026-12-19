module
public import TwoTermWeylLawLean.Upgrade58.HeatGrowth

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

variable {G : bulk Ω →L[ℂ] SpaceY Ω} {a : ℝ} {A : mixedSpace G D →L[ℂ] mixedSpace G D}

theorem test_change (hΩ : Domain Ω) (hg : IsTrace Ω G) (ha : MixedForm G D T a A)
    (hR : Realization Ω D U R) (j : ℕ) (x : mixedSpace G D) :
    let y := insertField hΩ hg (hR.1 j).1.choose
    ⟪x,A y⟫.re - (R.μ j+a)*⟪entry G D x,entry G D y⟫.re ≤
      ‖wallMap G D x‖*(‖T-U‖*‖wallVector hR j‖) := by
  have := mixed_complete hΩ G D
  let Q := wallMap G D
  let B := A + Q.adjoint.comp ((U-T).comp Q)
  have hb : MixedForm G D U a B := by
    intro x y
    change ⟪x,A y + Q.adjoint (U (Q y) - T (Q y))⟫ = _
    rw [inner_add_right,ContinuousLinearMap.adjoint_inner_right,inner_sub_right,ha]
    unfold Q
    ring
  intro y
  have hv : ⟪x,B y⟫ = ((R.μ j+a:ℝ):ℂ)*⟪entry G D x,entry G D y⟫ :=
    (hR.decomposition hΩ hg hb).eigen j x
  have hy : wallMap G D y = wallVector hR j := hg.field hΩ (hR.1 j).1.choose.1
  have he : ⟪x,A y⟫ - ((R.μ j+a:ℝ):ℂ)*⟪entry G D x,entry G D y⟫ =
      ⟪wallMap G D x,(T-U) (wallVector hR j)⟫ := by
    rw [← hv,ha,hb,hy,show (T-U) (wallVector hR j) =
      T (wallVector hR j) - U (wallVector hR j) from rfl,inner_sub_right]
    ring
  rw [← Complex.re_ofReal_mul,← Complex.sub_re,he]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((T-U).le_opNorm _) (norm_nonneg _)))

theorem spectrum_floor (hΩ : Domain Ω) (hu : U.IsSymmetric) (hR : Realization Ω D U R) :
    ∃ c : ℝ, ∀ j, -c ≤ R.μ j := by
  obtain ⟨G,hg⟩ := bounded_trace hΩ
  obtain ⟨c,B,hb,_,hc⟩ := mixed_form hΩ hg D U hu
  refine ⟨c,fun j => ?_⟩
  let y := insertField hΩ hg (hR.1 j).1.choose
  have hd := hR.decomposition hΩ hg hb
  have h : 0 ≤ ⟪y,B y⟫.re := by linarith [hc y,sq_nonneg ‖y‖]
  have he : ⟪y,B y⟫ = ((R.μ j+c:ℝ):ℂ) := by
    have hh := hd.eigen j y
    rw [inner_self_eq_norm_sq_to_K,hd.orth.1 j] at hh
    simpa using hh
  rw [he,Complex.ofReal_re] at h
  linarith

end Weyl.Riesz
