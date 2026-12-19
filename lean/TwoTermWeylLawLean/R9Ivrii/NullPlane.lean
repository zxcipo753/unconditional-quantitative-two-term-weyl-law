module
public import TwoTermWeylLawLean.R9Ivrii.DiagonalDegree
import Mathlib.Algebra.MvPolynomial.Funext

/-! ## Two null directions in a chart whose sum detects the top form

Reflect the given null direction in a variable vector. A single open
condition on that vector ensures both directions are in the chart and
their sum is a nonzero multiple of a direction of full degree. -/

public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal.NullArc

variable {I K : Type} {P : MvPolynomial I ℝ} [Field K] [Algebra ℝ K]

theorem top_ne (hp : P ≠ 0) : topForm P ≠ 0 := by
  obtain ⟨i,hi,h⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hp) Finsupp.degree
  have hd : i.degree = P.totalDegree := h.symm
  intro he
  apply mem_support_iff.mp hi
  have hh := congrArg (fun R : MvPolynomial I ℝ => R.coeff i) he
  simpa [topForm,coeff_homogeneousComponent,hd] using hh

theorem open_top (hp : P ≠ 0) {F : MvPolynomial I K} (hf : F ≠ 0) :
    ∃ w : I → K, aeval w (topForm P) ≠ 0 ∧ eval w F ≠ 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  have hm : map (algebraMap ℝ K) (topForm P) ≠ 0 :=
    (map_injective _ (algebraMap ℝ K).injective).ne (top_ne hp) |>.trans_eq (map_zero _)
  by_contra! he
  apply mul_ne_zero hm hf
  apply MvPolynomial.funext
  intro w
  rw [map_mul,map_zero,eval_map,← aeval_def]
  exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun h => he w h)

variable [Fintype I]

theorem reflected_open (hp : P ≠ 0) {u : I → K} {j : I} (hu : u j = 1) :
    ∃ w : I → K, aeval w (topForm P) ≠ 0 ∧ w ⬝ᵥ w ≠ 0 ∧ w ⬝ᵥ u ≠ 0 ∧
      bounce w u j ≠ 0 := by
  classical
  let z : I → MvPolynomial I K := X
  let F := (z ⬝ᵥ z) * (z ⬝ᵥ (C ∘ u)) * bounce z (C ∘ u) j
  have he (w : I → K) : eval w F = (w ⬝ᵥ w) * (w ⬝ᵥ u) * bounce w u j := by
    have hz : eval w ∘ z = w := funext fun _ => eval_X _
    have hc : eval w ∘ (C ∘ u) = u := funext fun _ => eval_C _
    unfold F
    rw [map_mul,map_mul,RingHom.map_dotProduct,RingHom.map_dotProduct,
      show eval w (bounce z (C ∘ u) j) = _ from congrFun (map_bounce (eval w) z (C ∘ u)) j,hz,hc]
  have hf : F ≠ 0 := by
    intro h
    have hh := he (Pi.single j 1)
    rw [h,map_zero] at hh
    norm_num [bounce,single_dotProduct,hu] at hh
  obtain ⟨w,hw,h⟩ := open_top hp hf
  rw [he] at h
  simp only [ne_eq,mul_eq_zero,not_or] at h
  exact ⟨w,hw,h.1.1,h.1.2,h.2⟩

theorem null_diagonal (hp : P ≠ 0) {u : I → K} {j : I} (hu : u j = 1)
    (hn : u ⬝ᵥ u = 0) :
    ∃ s t : I → K, s ⬝ᵥ s = 0 ∧ t ⬝ᵥ t = 0 ∧ s j ≠ 0 ∧ t j ≠ 0 ∧
      aeval (s+t) (topForm P) ≠ 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  obtain ⟨w,hw,hv,ha,hb⟩ := reflected_open hp hu
  refine ⟨(w ⬝ᵥ w) • u,-bounce w u,?_,?_,?_,?_,?_⟩
  · rw [smul_dotProduct,dotProduct_smul,hn,smul_zero,smul_zero]
  · rw [neg_dotProduct,dotProduct_neg,neg_neg,bounce_norm,hn,mul_zero]
  · simpa [hu] using hv
  · simpa using hb
  · rw [← sub_eq_add_neg,bounce,sub_sub_cancel,top_scale]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero ha)) hw

end Ivrii.Formal.NullArc
