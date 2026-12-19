module
public import TwoTermWeylLawLean.R9Ivrii.TaylorComp
public import TwoTermWeylLawLean.R9Ivrii.RegularMap
public import TwoTermWeylLawLean.R9Ivrii.Cover

/-! ## From flat Fréchet derivatives to scalar formal equality

The target of the flat displacement may be a normed space. The
argument passes to scalar coordinates only by continuous linear maps. -/

public section
noncomputable section
open Filter MvPowerSeries
open scoped Topology ContDiff
namespace Ivrii

variable {σ Z Y : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : Z} {f g : Z → Y}

theorem mixed_flat (v : σ → Z) (l : List σ) (L : Y →L[ℝ] ℝ)
    (hf : ContDiffAt ℝ ∞ f x) (hn : iteratedFDeriv ℝ l.length f x = 0) :
    mixed v l (L ∘ f) x = 0 := by
  induction l generalizing Y with
  | nil =>
    have hz : f x = 0 := norm_eq_zero.mp (by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ),show iteratedFDeriv ℝ 0 f x = 0 from hn,norm_zero])
    rw [mixed,Function.comp_apply,hz,map_zero]
  | cons i l ih =>
    let D := L.comp (ContinuousLinearMap.apply ℝ Y (v i))
    have he : dirDiff (v i) (L ∘ f) =ᶠ[𝓝 x] D ∘ fderiv ℝ f := by
      filter_upwards [(hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy
      unfold dirDiff
      rw [fderiv_comp _ L.differentiableAt (hy.differentiableAt one_ne_zero),L.fderiv]
      rfl
    rw [mixed,(mixed_congr he v l).self_of_nhds]
    apply ih D (hf.fderiv_right (by simp))
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_fderiv,show iteratedFDeriv ℝ (l.length + 1) f x = 0 from hn,norm_zero]

variable [Fintype σ]

theorem taylorAt_flat (v : σ → Z) (L : Y →L[ℝ] ℝ) (hf : ContDiffAt ℝ ∞ f x)
    (hn : ∀ k, iteratedFDeriv ℝ k f x = 0) : taylorAt v x (L ∘ f) = 0 := by
  ext d
  rw [taylorAt_coeff,mixed_flat v _ L hf (hn _),zero_div,coeff_zero]

theorem taylorAt_eq_of_flat (v : σ → Z) (L : Y →L[ℝ] ℝ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hn : ∀ k, iteratedFDeriv ℝ k (fun y => f y - g y) x = 0) :
    taylorAt v x (L ∘ f) = taylorAt v x (L ∘ g) := by
  have he := taylorAt_flat v L (hf.sub hg) hn
  have hl : (L ∘ (fun y => f y - g y)) = (fun y => (L ∘ f) y - (L ∘ g) y) := by
    ext
    simp
  rw [hl,taylorAt_sub v (L.contDiff.contDiffAt.comp x hf)
    (L.contDiff.contDiffAt.comp x hg),sub_eq_zero] at he
  exact he

variable {d q : ℕ} {Ω : Set (E d)} {U : Set (E (2*d-2))}
    {p : E (2*d-2) → State d} {a : E (2*d-2)}

theorem undetected_flat (h : Domain ∞ Ω) (hp : Chart ∞ Ω U p) (ha : a ∈ U)
    (hz : p a ∈ fixed Ω q) (hn : ¬∃ k, Detected Ω q (p a) k) (k : ℕ) :
    iteratedFDeriv ℝ k (displacement Ω q ∘ p) a = 0 := by
  by_cases hk : k = 0
  · subst k
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_zero,Function.comp_apply,displacement,hz.2,sub_self,norm_zero]
  obtain ⟨hs,hf⟩ := hz.1.chart_smooth h le_rfl hp ha rfl
  by_contra hne
  exact hn ⟨k,Nat.pos_of_ne_zero hk,U,p,a,hp.lower (by simp),ha,rfl,hs,hf.of_le (by simp),hne⟩

end Ivrii
