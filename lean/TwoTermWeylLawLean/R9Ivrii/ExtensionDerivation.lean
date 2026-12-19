module
public import TwoTermWeylLawLean.R9Ivrii.DependentConjugate
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.FieldTheory.Differential.Basic

/-! ## Derivations on arbitrary separable extensions and the algebraic closure -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

open KaehlerDifferential
variable {L : Type} [Field L] (M : Type) [Field M] [Algebra L M]

theorem extend_derivation [Algebra.IsSeparable L M] (d : Derivation ℤ L L) :
    ∃ e : Derivation ℤ M M, ∀ x, e (algebraMap L M x) = algebraMap L M (d x) := by
  let _ := Algebra.FormallyEtale.of_isSeparable L M
  let f := (Algebra.linearMap L M).comp d.liftKaehlerDifferential
  let g := (LinearMap.liftBaseChange M f).comp
    (tensorKaehlerEquivOfFormallyEtale ℤ L M).symm.toLinearMap
  refine ⟨g.compDer (D ℤ M),fun x => ?_⟩
  change g (D ℤ M (algebraMap L M x)) = _
  simp only [g,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul,one_smul,f,Derivation.liftKaehlerDifferential_comp_D]
  rfl

theorem extend_zero [Algebra.IsSeparable L M] (e : Derivation ℤ M M)
    (h : ∀ x, e (algebraMap L M x) = 0) : ∀ z, e z = 0 := by
  let _ : Differential L := ⟨0⟩
  let _ : Differential M := ⟨e⟩
  let _ : DifferentialAlgebra L M := ⟨fun x => (h x).trans (map_zero _).symm⟩
  intro z
  let p := minpoly L z
  have hs : IsSeparable L z := Algebra.IsSeparable.isSeparable L z
  have h0 : Polynomial.aeval z p = 0 := minpoly.aeval _ _
  have hz : Differential.mapCoeffs p = 0 := by
    ext i
    rw [Differential.coeff_mapCoeffs,Polynomial.coeff_zero]
    rfl
  have hd := Differential.deriv_aeval_eq z p
  rw [h0,map_zero,hz,map_zero,zero_add] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left (hs.aeval_derivative_ne_zero h0)

end Ivrii.Formal
