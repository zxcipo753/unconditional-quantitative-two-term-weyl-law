module
public import TwoTermWeylLawLean.R9Ivrii.AnchoredWord

/-! ## Perturbing the pencil over the constant field of the chosen mark -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {L K : Type} [Field L] [Field K] {a : Fin n → K}

theorem free_perturbation [Algebra L K] (r : Fin n)
    (hi : AlgebraicIndependent L (others r a)) :
    AlgebraicIndependent L (perturb r a) := by
  let p := fill r (fun i : Others r => (Sum.inr i : Unit ⊕ Others r)) (.inl ())
  have hp : Function.LeftInverse (Sum.elim (fun _ : Unit => r) Subtype.val) p := by
    intro i
    by_cases hi : i = r <;> simp [p,fill,hi]
  have hh := (independent_variable hi (a r)).comp p hp.injective
  convert hh using 1
  funext i
  by_cases hi : i = r <;> simp [p,perturb,fill,hi]

theorem field_perturbation (r : Fin n) (j : L →+* K)
    (h : FreeDirection j.fieldRange a) (E : Subfield L) :
    let _ : Algebra E K := (j.comp (algebraMap E L)).toAlgebra
    AlgebraicIndependent E (perturb r a) := by
  let f := j.comp (algebraMap E L)
  let _ : Algebra E K := f.toAlgebra
  have hle : f.fieldRange ≤ j.fieldRange := by
    intro x hx
    obtain ⟨t,rfl⟩ := RingHom.mem_fieldRange.mp hx
    exact RingHom.mem_fieldRange.mpr ⟨t.val,rfl⟩
  have hf : AlgebraicIndependent f.fieldRange (others r a) :=
    (monomial_independence _ _).mpr (subfield_independent hle
      ((monomial_independence _ _).mp (h.free r)))
  exact free_perturbation r (independent_along f hf)

end Ivrii.Formal.NullArc
