module
public import TwoTermWeylLawLean.R9Ivrii.SectionVariationC

/-! # An ordinary tangent section through the chosen sheet -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.TangentSlice
open Polynomial

variable {n : ℕ} {L : Type} [Field L] [Algebra ℂ L]
  {c : Vars n → L} {i : Fin n} {y : L} (w : TangentSlice c y i) (e : Axes n)

theorem tangent_rate (F : MvPolynomial (Axis n) ℂ) :
    let _ : Differential L := ⟨w.G⟩
    Differential.mapCoeffs (lineSectionPolyC e w.params F) =
      C (w.G w.T) * (X - C y) *
        lineSectionPolyC e w.params (MvPolynomial.pderiv (e (some i)) F) := by
  dsimp only
  rw [params,w.section_rate e w.T w.U F,w.offset_rate,map_mul,map_neg]
  ring

variable (hc : AlgebraicIndependent ℂ c) {F : MvPolynomial (Axis n) ℂ}
  (hir : Irreducible F) (hd : 2 ≤ F.totalDegree)

include hc hir hd in
theorem ordinary (hy : (lineSectionPolyC e c F).eval y = 0) :
    let f := lineSectionPolyC e w.params F
    f.eval y = 0 ∧ (derivative f).eval y = 0 ∧
      (derivative (derivative f)).eval y ≠ 0 ∧
      (lineSectionPolyC e w.params (MvPolynomial.pderiv (e (some i)) F)).eval y ≠ 0 := by
  let _ : Differential L := ⟨w.G⟩
  let f := lineSectionPolyC e w.params F
  let g := lineSectionPolyC e w.params (MvPolynomial.pderiv (e (some i)) F)
  have hrate : Differential.mapCoeffs f = C (w.G w.T) * (X - C y) * g := w.tangent_rate e F
  have hp : c (.inr i) + c (.inl i)*y = w.U + w.T*y := by rw [U]; ring
  have he : line c i (c (.inl i)) (c (.inr i)) = c := by
    funext j
    rcases j with j|j <;> by_cases hj : j = i <;> simp [line,hj]
  have hs := slope_change (c := c) (i := i) e hp F
  dsimp only at hs
  rw [he] at hs
  have hz : f.eval y = 0 := hs.1.symm.trans hy
  have h1 : (derivative f).eval y = 0 := by
    have h := eval_rate w.G f y
    dsimp only at h
    rw [hz,map_zero,hrate,eval_mul,eval_mul,eval_sub,eval_C,eval_X,eval_C,sub_self,
      mul_zero,zero_mul,zero_add,w.height,mul_one] at h
    exact h.symm
  have hg : g.eval y ≠ 0 := by
    intro h
    apply simple_eval e hc hir hd hy
    exact hs.2.trans (show (derivative f).eval y + (c (.inl i) - w.T) * g.eval y = 0 by
      rw [h1,h,mul_zero,zero_add])
  refine ⟨hz,h1,?_,hg⟩
  intro h2
  have h := eval_rate w.G (derivative f) y
  dsimp only at h
  rw [h1,map_zero,rate_derivative,hrate,h2,zero_mul,add_zero] at h
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,eval_add,eval_mul,
    eval_sub,eval_C,eval_X,sub_self,mul_zero,zero_mul,add_zero,zero_add,
    sub_zero,mul_one] at h
  exact mul_ne_zero w.speed hg h.symm

include hc hir hd in
theorem other_simple {z : L} (hne : z ≠ y)
    (hz : (lineSectionPolyC e w.params F).eval z = 0) :
    (derivative (lineSectionPolyC e w.params F)).eval z ≠ 0 := by
  let _ : Differential L := ⟨w.G⟩
  let f := lineSectionPolyC e w.params F
  let g := lineSectionPolyC e w.params (MvPolynomial.pderiv (e (some i)) F)
  have hrate : Differential.mapCoeffs f = C (w.G w.T) * (X - C y) * g := w.tangent_rate e F
  intro h0
  have h := eval_rate w.G f z
  dsimp only at h
  change f.eval z = 0 at hz
  change (derivative f).eval z = 0 at h0
  rw [hz,map_zero,h0,zero_mul,add_zero,hrate,eval_mul,eval_mul,eval_sub,eval_C,eval_X,eval_C] at h
  have hg : g.eval z = 0 := (mul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero w.speed (sub_ne_zero.mpr hne))
  obtain ⟨a,b,hd',hp⟩ := w.generic_at hc hne
  have hs := slope_change (c := c) (i := i) e hp F
  exact simple_eval e hd' hir hd (hs.1.trans hz)
    (hs.2.trans (show (derivative f).eval z + (a - w.T) * g.eval z = 0 by
      rw [h0,hg,mul_zero,zero_add]))

end Ivrii.Formal.TangentSlice
