module
public import TwoTermWeylLawLean.R9Ivrii.ContactPencil

/-! ## Central values of a variation

Full rank is equivalent to a trivial kernel on the central tangent
space. This test is applied to changing affine charts on line space. -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {p u : V n} {w : Weights n} {c : Vars n → R n}

def centerVec {ι : Type} (u : ι → R n) : ι → ℝ := fun i => constantCoeff (u i)

theorem center_dot (u v : V n) :
    constantCoeff (u ⬝ᵥ v) = centerVec u ⬝ᵥ centerVec v := by
  simp only [centerVec,dotProduct,map_sum,map_mul]

theorem center_add (u v : V n) : centerVec (u+v) = centerVec u + centerVec v := by
  funext i
  exact map_add constantCoeff _ _

theorem center_sub (u v : V n) : centerVec (u-v) = centerVec u - centerVec v := by
  funext i
  exact map_sub constantCoeff _ _

theorem center_smul (a : R n) (v : V n) :
    centerVec (a • v) = constantCoeff a • centerVec v := by
  funext i
  exact map_mul constantCoeff _ _

def centralMatrix (c : Vars n → R n) :=
  Matrix.of fun i j => constantCoeff (pderiv j (c i))

theorem centralMatrix_apply (c : Vars n → R n) (w : Weights n) (i : Vars n) :
    (centralMatrix c).mulVec (centerVec w) i = constantCoeff (vary w (c i)) := by
  rw [Matrix.mulVec,dotProduct_comm,vary_apply,map_sum]
  simp only [dotProduct,centerVec,centralMatrix,Matrix.of_apply,map_mul]

theorem centralMatrix_nonsingular :
    (centralMatrix c).det ≠ 0 ↔ ∀ w : Weights n,
      (∀ i, constantCoeff (vary w (c i)) = 0) → centerVec w = 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hi w hw
    apply hi
    rw [Matrix.mulVec_zero]
    funext i
    exact (centralMatrix_apply c w i).trans (hw i)
  · intro h
    have hinj : Function.Injective (centralMatrix c).mulVecLin := by
      rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro y hy
      let w : Weights n := fun i => C (y i)
      have he : centerVec w = y := by ext; simp [w,centerVec]
      have hh : (centralMatrix c).mulVec (centerVec w) = 0 := by rw [he]; exact hy
      exact he.symm.trans (h w fun i => (centralMatrix_apply c w i).symm.trans (congrFun hh i))
    exact hinj

theorem Full.kernel (hf : Full p u)
    (hp : centerVec (variation w p) = 0) (hu : centerVec (variation w u) = 0) :
    centerVec w = 0 := by
  obtain ⟨e,c,he,hc,hd⟩ := hf
  have hz (i : Axis n) : constantCoeff (vary w (p i)) = 0 := congrFun hp i
  have hv (i : Axis n) : constantCoeff (vary w (u i)) = 0 := congrFun hu i
  have h1 (i : Fin n) : constantCoeff (vary w (c (.inl i))) = 0 := by
    have hh := hv (e (some i))
    rw [(hc i).1,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
      hv,mul_zero,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left he
  apply (centralMatrix_nonsingular (c := c)).mp hd w
  rintro (i|i)
  · exact h1 i
  · have hh := hz (e (some i))
    rw [(hc i).2,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,
      map_add,map_mul,map_mul,hz,h1,mul_zero,mul_zero,add_zero,add_zero] at hh
    exact hh

theorem center_stationary_normal {G : Graph n} (hg : G.Incident p)
    (hp : centerVec (variation w p) = 0) :
    centerVec (variation w (G.normal p)) = 0 := by
  have hz (f : MvPowerSeries (Fin n) ℝ) :
      constantCoeff (vary w (subst (G.arg p) f)) = 0 := by
    have hd : vary w (subst (G.arg p) f) =
        ∑ i, subst (G.arg p) (pderiv i f) * vary w (G.arg p i) := by
      rw [vary_apply]
      simp_rw [subst_partial (Graph.admissible hg),Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [vary_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [hd,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have h0 : constantCoeff (vary w (p (G.axes (some i)))) = 0 := congrFun hp _
    rw [map_mul,Graph.arg,map_sub,vary_const,sub_zero,h0,mul_zero]
  funext i
  change constantCoeff (vary w (G.normal p i)) = 0
  unfold Graph.normal
  cases G.axes.symm i with
  | none => rw [Derivation.map_one_eq_zero,map_zero]
  | some j => rw [map_neg,map_neg,hz,neg_zero]

end Ivrii.Formal
