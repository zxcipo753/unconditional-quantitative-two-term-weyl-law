module
public import TwoTermWeylLawLean.R9Ivrii.RelativeDisjoint

/-! ## The finite extension and the marked field may be embedded arbitrarily -/

public section
noncomputable section
open IntermediateField
open scoped TensorProduct
namespace Ivrii.Formal

variable {F A E : Type*} [Field F] [Field A] [Field E] [Algebra F A] [Algebra F E]

theorem closed_image [IsIntegrallyClosedIn F E] {K : Type*} [Field K]
    [Algebra F K] (e : E →ₐ[F] K) : IsIntegrallyClosedIn F e.fieldRange := by
  let b := e.equivFieldRange
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap F e.fieldRange).injective,?_⟩
  intro x hx
  obtain ⟨r,hr⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp (hx.map b.symm.toAlgHom)
  exact ⟨r,(b.commutes r).symm.trans ((congrArg b hr).trans (b.apply_symm_apply x))⟩

theorem disjoint_images [CharZero F] [FiniteDimensional F A] [IsIntegrallyClosedIn F E]
    {K : Type*} [Field K] [Algebra F K] (e : E →ₐ[F] K) (a : A →ₐ[F] K) :
    e.fieldRange.LinearDisjoint a.fieldRange := by
  let _ : IsIntegrallyClosedIn F e.fieldRange := closed_image e
  let _ : FiniteDimensional F a.fieldRange := a.equivFieldRange.toLinearEquiv.finiteDimensional
  exact (finite_disjoint a.fieldRange e.fieldRange).symm

theorem disjoint_tensor (F E A : Type*) [Field F] [Field E] [Field A]
    [Algebra F E] [Algebra F A] [CharZero F] [FiniteDimensional F A]
    [IsIntegrallyClosedIn F E] : IsField (E ⊗[F] A) := by
  apply IntermediateField.LinearDisjoint.isField_of_forall
  intro K _ _ e a
  exact disjoint_images e a

end Ivrii.Formal
