module
public import TwoTermWeylLawLean.R9Ivrii.TangentProjection

/-! # Partial derivatives when one coordinate in a line section moves -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.TangentSlice
open Polynomial

variable {n : ℕ} {L : Type} [Field L] [Algebra ℂ L]
    {c : Vars n → L} {i : Fin n} {z a b r s : L} (e : Axes n)

theorem slope_change (h : b + a*z = s + r*z) (F : MvPolynomial (Axis n) ℂ) :
    let f := lineSectionPolyC e (line c i a b) F
    let g := lineSectionPolyC e (line c i r s) F
    f.eval z = g.eval z ∧
      (derivative f).eval z = (derivative g).eval z +
        (a-r) * (lineSectionPolyC e (line c i r s) (MvPolynomial.pderiv (e (some i)) F)).eval z := by
  let v (a b : L) (j : Axis n) : L[X] :=
    match e.symm j with
    | none => X
    | some k => C (line c i a b (.inr k)) + C (line c i a b (.inl k)) * X
  have he (j) : (v a b j).eval z = (v r s j).eval z ∧
      (derivative (v a b j)).eval z = (derivative (v r s j)).eval z +
        (a-r) * (if j = e (some i) then 1 else 0) := by
    obtain ⟨_|k,rfl⟩ := e.surjective j
    · simp [v]
    by_cases hk : k = i
    · subst k; simp [v,h]
    · simp [v,line,hk]
  change (MvPolynomial.aeval (v a b) F).eval z = (MvPolynomial.aeval (v r s) F).eval z ∧
    (derivative (MvPolynomial.aeval (v a b) F)).eval z =
      (derivative (MvPolynomial.aeval (v r s) F)).eval z +
      (a-r) * (MvPolynomial.aeval (v r s) (MvPolynomial.pderiv (e (some i)) F)).eval z
  induction F using MvPolynomial.induction_on with
  | C t =>
    simp only [MvPolynomial.aeval_C,MvPolynomial.pderiv_C,map_zero,eval_zero,mul_zero,add_zero,and_self]
  | add f g hf hg =>
    simp only [map_add,eval_add,hf.1,hg.1,hf.2,hg.2,true_and]
    ring
  | mul_X f j hf =>
    simp only [MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,Pi.single_apply,map_add,map_mul,MvPolynomial.aeval_X,
      derivative_mul,eval_add,eval_mul]
    rw [hf.1,(he j).1]
    refine ⟨rfl,?_⟩
    have hx : (MvPolynomial.aeval (v r s)
        (if j = e (some i) then (1 : MvPolynomial (Axis n) ℂ) else 0)).eval z =
        if j = e (some i) then 1 else 0 := by split <;> simp
    rw [hf.2,(he j).2,hx]
    ring

variable {y : L} (w : TangentSlice c y i)

theorem section_rate (u v : L) (F : MvPolynomial (Axis n) ℂ) :
    let _ : Differential L := ⟨w.G⟩
    Differential.mapCoeffs (lineSectionPolyC e (line c i u v) F) =
      (C (w.G v) + C (w.G u) * X) *
        lineSectionPolyC e (line c i u v) (MvPolynomial.pderiv (e (some i)) F) := by
  let _ : Differential L := ⟨w.G⟩
  let par := line c i u v
  let p (j : Axis n) : L[X] :=
    match e.symm j with
    | none => X
    | some k => C (par (.inr k)) + C (par (.inl k)) * X
  have hx (j) : Differential.mapCoeffs (p j) =
      (C (w.G v) + C (w.G u) * X) *
        MvPolynomial.aeval p (MvPolynomial.pderiv (e (some i)) (MvPolynomial.X j : MvPolynomial (Axis n) ℂ)) := by
    obtain ⟨_|k,rfl⟩ := e.surjective j
    · simp [p]
    have he (t : L) : Differential.mapCoeffs (C t) = C (w.G t) :=
      Differential.mapCoeffs_C t
    by_cases hk : k = i
    · subst k
      simp [p,par,Derivation.leibniz,he,smul_eq_mul]
    · simp [p,par,line,hk,Derivation.leibniz,he,w.slopes,w.offsets k hk]
  change Differential.mapCoeffs (MvPolynomial.aeval p F) =
    (C (w.G v) + C (w.G u) * X) * MvPolynomial.aeval p (MvPolynomial.pderiv (e (some i)) F)
  induction F using MvPolynomial.induction_on with
  | C t =>
    rw [MvPolynomial.pderiv_C,map_zero,mul_zero,MvPolynomial.aeval_C,
      IsScalarTower.algebraMap_apply ℂ L L[X],Polynomial.algebraMap_eq,Differential.mapCoeffs_C]
    change C (w.G _) = _
    rw [w.constants,map_zero]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add,mul_add]
  | mul_X f j hf =>
    rw [map_mul,Derivation.leibniz,MvPolynomial.aeval_X,hx,hf,
      MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,MvPolynomial.aeval_X,
      smul_eq_mul,smul_eq_mul]
    ring

omit [Algebra ℂ L] in
theorem eval_rate (G : Derivation ℤ L L) (f : L[X]) (t : L) :
    let _ : Differential L := ⟨G⟩
    G (f.eval t) = (Differential.mapCoeffs f).eval t + (derivative f).eval t * G t := by
  let _ : Differential L := ⟨G⟩
  have h := Differential.deriv_aeval_eq t f
  simp only [coe_aeval_eq_eval] at h
  exact h

omit [Algebra ℂ L] in
theorem rate_derivative [Differential L] (p : L[X]) :
    Differential.mapCoeffs (derivative p) = derivative (Differential.mapCoeffs p) := by
  ext k
  simp only [Differential.coeff_mapCoeffs,coeff_derivative,Derivation.leibniz,smul_eq_mul,
    map_add,Derivation.map_natCast,Derivation.map_one_eq_zero,zero_mul,add_zero,mul_comm]

end Ivrii.Formal.TangentSlice
