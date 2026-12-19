module
public import TwoTermWeylLawLean.R9Ivrii.Lift
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-! ## Extending optical derivations to the phase fraction field

Use the first-order homomorphism into the dual numbers. Since a
nonzero series maps to a unit, localization needs no chosen quotients. -/

@[expose] public section
noncomputable section
open TrivSqZeroExt
namespace Ivrii.Formal

variable {A : Type} [CommRing A] [Algebra ℝ A] [IsDomain A]

def firstOrder (L : Type) [Field L] [Algebra A L] (D : Derivation ℝ A A) :
    A →+* TrivSqZeroExt L L where
  toFun a := (algebraMap A L a,algebraMap A L (D a))
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp <;> rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · simp
      rfl
    · simp only [snd_mk,Derivation.leibniz,smul_eq_mul,map_add,map_mul]
      rw [mul_comm (algebraMap A L y)]
      rfl

theorem fraction_variation (L : Type) [Field L] [Algebra A L] [IsFractionRing A L]
    (D : Derivation ℝ A A) :
    ∃ δ : Derivation ℤ L L, ∀ a, δ (algebraMap A L a) = algebraMap A L (D a) := by
  have hu (x : nonZeroDivisors A) : IsUnit (firstOrder L D x) := by
    rw [isUnit_iff_isUnit_fst,isUnit_iff_ne_zero]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors x.2
  let f : L →+* TrivSqZeroExt L L := IsLocalization.lift hu
  have hf (x : A) : f (algebraMap A L x) = firstOrder L D x := IsLocalization.lift_eq hu x
  have h1 (x : L) : (f x).fst = x := by
    have he : (fstHom L L L).toRingHom.comp f = RingHom.id L := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors A)
      ext t
      change (f (algebraMap A L t)).fst = algebraMap A L t
      rw [hf]
      rfl
    exact DFunLike.congr_fun he x
  let d : L →+ L := (sndHom L L).toAddMonoidHom.comp f.toAddMonoidHom
  have hd (x y : L) : d.toIntLinearMap (x*y) =
      x • d.toIntLinearMap y + y • d.toIntLinearMap x := by
    change (f (x*y)).snd = x • (f y).snd + y • (f x).snd
    rw [map_mul,snd_mul,h1,h1,op_smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_comm _ y]
  refine ⟨Derivation.mk' d.toIntLinearMap hd,fun a => ?_⟩
  change (f (algebraMap A L a)).snd = _
  rw [hf]
  rfl

end Ivrii.Formal
