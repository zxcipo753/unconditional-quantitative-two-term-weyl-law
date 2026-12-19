module
public import TwoTermWeylLawLean.R9Ivrii.TangentFactor

/-! # A transverse power series family of generic sections -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.TangentSlice
open Polynomial

variable {n : ℕ} {L : Type} [Field L] [Algebra ℂ L]
  {c : Vars n → L} {i : Fin n} {y : L} (w : TangentSlice c y i) (e : Axes n)

def perturb (d : Vars n → L) (i : Fin n) : Vars n → PowerSeries L :=
  Function.update (PowerSeries.C ∘ d) (.inr i) (PowerSeries.C (d (.inr i)) + PowerSeries.X)

omit [Algebra ℂ L] in
theorem perturb_zero (d : Vars n → L) (i : Fin n) :
    PowerSeries.constantCoeff ∘ perturb d i = d := by
  funext j
  by_cases hj : j = .inr i
  · simp [perturb,hj]
  · simp [perturb,hj]

theorem perturb_free (hc : AlgebraicIndependent ℂ c) :
    AlgebraicIndependent ℂ (perturb w.params i) := by
  let d := Function.update (C ∘ w.params) (.inr i) (C w.U + X)
  let f : L[X] →ₐ[ℂ] L := (aeval (c (.inl i) - w.U)).restrictScalars ℂ
  have he : f ∘ d = line c i w.T (c (.inl i)) := by
    funext j
    rcases j with j|j <;> by_cases hj : j = i <;> simp [f,d,params,line,hj]
  have hd : AlgebraicIndependent ℂ d := .of_comp f (by rw [he]; exact w.generic_slope hc)
  let g : L[X] →ₐ[ℂ] PowerSeries L := (coeToPowerSeries.algHom L).restrictScalars ℂ
  have hcoe (p) : g p = (p : PowerSeries L) := by
    simp [g]
  have hgi : Function.Injective g := fun p q h =>
    Polynomial.coe_injective L ((hcoe p).symm.trans (h.trans (hcoe q)))
  have hg : g ∘ d = perturb w.params i := by
    funext j
    rw [Function.comp_apply,hcoe]
    by_cases hj : j = .inr i
    · simp [d,perturb,hj,params]
    · simp [d,perturb,hj]
  rw [← hg]
  exact hd.map' hgi

def residue (L : Type) [Field L] [Algebra ℂ L] : PowerSeries L →ₐ[ℂ] L :=
  { PowerSeries.constantCoeff with
    commutes' := fun r => by simp [PowerSeries.algebraMap_apply] }

theorem reduction (d : Vars n → L) (i : Fin n) (F : MvPolynomial (Axis n) ℂ) :
    (lineSectionPolyC e (perturb d i) F).map PowerSeries.constantCoeff = lineSectionPolyC e d F :=
  (lineSectionPolyC_map (residue L) e (perturb d i) F).trans
    (congrArg (fun u => lineSectionPolyC e u F) (perturb_zero d i))

theorem reduction_at (d : Vars n → L) (i : Fin n) (F : MvPolynomial (Axis n) ℂ) (t : L) :
    PowerSeries.constantCoeff ((lineSectionPolyC e (perturb d i) F).eval (PowerSeries.C t)) =
      (lineSectionPolyC e d F).eval t := by
  rw [← reduction e d i F,← eval_map_apply,PowerSeries.constantCoeff_C]

theorem perturb_first (d : Vars n → L) (i : Fin n) (F : MvPolynomial (Axis n) ℂ) (t : L) :
    PowerSeries.coeff 1 ((lineSectionPolyC e (perturb d i) F).eval (PowerSeries.C t)) =
      (lineSectionPolyC e d (MvPolynomial.pderiv (e (some i)) F)).eval t := by
  let p := lineSectionPolyC e (perturb d i)
  let q := lineSectionPolyC e d
  have hx (j) : PowerSeries.coeff 1 ((p (MvPolynomial.X j)).eval (PowerSeries.C t)) =
      (q (MvPolynomial.pderiv (e (some i)) (MvPolynomial.X j))).eval t := by
    obtain ⟨_|k,rfl⟩ := e.surjective j
    · simp [p,q,lineSectionPolyC]
    by_cases hk : k = i
    · subst k
      simp [p,q,lineSectionPolyC,perturb]
    · simp [p,q,lineSectionPolyC,perturb,hk]
  induction F using MvPolynomial.induction_on with
  | C r =>
    simp [lineSectionPolyC,IsScalarTower.algebraMap_apply ℂ (PowerSeries L) (PowerSeries L)[X],
      PowerSeries.algebraMap_apply]
  | add f g hf hg =>
    unfold lineSectionPolyC at *
    rw [map_add,eval_add,map_add,hf,hg,map_add,map_add,eval_add]
  | mul_X f j hf =>
    have hp (a b) : p (a*b) = p a * p b := map_mul (MvPolynomial.aeval _) a b
    have hq (a b) : q (a*b) = q a * q b := map_mul (MvPolynomial.aeval _) a b
    have hq' (a b) : q (a+b) = q a + q b := map_add (MvPolynomial.aeval _) a b
    change PowerSeries.coeff 1 ((p _).eval _) = (q _).eval _
    rw [hp,eval_mul,PowerSeries.coeff_one_mul,hx,MvPolynomial.pderiv_mul,hq',hq,hq,eval_add,
      eval_mul,eval_mul]
    unfold p q
    rw [hf,reduction_at,reduction_at]
    ring

end Ivrii.Formal.TangentSlice
