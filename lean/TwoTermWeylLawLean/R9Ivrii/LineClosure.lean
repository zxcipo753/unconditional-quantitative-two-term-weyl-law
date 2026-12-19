module
public import TwoTermWeylLawLean.R9Ivrii.CommonRay

/-! ## Extending a line frame and its background to the algebraic closure -/

public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {n : ℕ} {L : Type} [Field L] {D : Vars n → Derivation ℤ L L} {c : Vars n → L}
    {E : Subfield L} {y z : L}

theorem trans_algebraicClosure {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : M} (h : Transcendental F v) :
    Transcendental (algebraicClosure F M).toSubfield v := by
  intro hv
  change IsAlgebraic (algebraicClosure F M) v at hv
  exact h (hv.restrictScalars F)

theorem enlarge_scalars {F M : Type} [Field F] [Field M] [Algebra F M]
    {P : Subfield M} (h : ∀ r, algebraMap F M r ∈ P)
    {v : M} (hv : IsAlgebraic F v) : IsAlgebraic P v := by
  let f := (algebraMap F M).codRestrict P h
  exact IsAlgebraic.ringHom_of_comp_eq f (RingHom.id M) hv f.injective rfl

namespace LineSystem

theorem active (h : LineSystem D c E) (ht : Transcendental E y)
    (hy : ∀ i, pencilOp D y i y = 0) : ∃ i, D (.inr i) y ≠ 0 := by
  by_contra! he
  apply ht
  apply algebraic_of_mem
  apply h.constants
  rintro (i|i)
  · have hh := hy i
    rw [pencilOp_apply,he,mul_zero,sub_zero] at hh
    exact hh
  · exact he i

variable [CharZero L]

theorem distinct (h : LineSystem D c E) (ht : Transcendental E y)
    (hz : Transcendental E z) (hne : z ≠ y)
    (hy : ∀ j, pencilOp D y j y = 0) (hv : ∀ j, pencilOp D z j z = 0)
    {i : Fin n} (hb : D (.inr i) y ≠ 0) (hb' : D (.inr i) z ≠ 0) :
    Transcendental (generated E (stationary (pencilOp D y) : Set L)) z := by
  let R := h.slice i
  let F := generated E (R.consts : Set L)
  have hF : R.Ground F := ⟨(h.base i).const_closure,fun _ hx => generated_mem _ hx⟩
  have H := hF.common_ray (hy i) hb (h.enlarged i ht hy hb)
    (hv i) hne (h.enlarged i hz hv hb')
  have hl : generated E (stationary (pencilOp D y) : Set L) ≤ R.incident F y :=
    generated_le ((le_generated _ _).trans (le_generated _ _))
      (fun _ hx => generated_mem _ (show _ ∈ R.fixedField y from fun _ => hx i))
  exact fun ha => H (algebraic_mono hl ha)

theorem extend (h : LineSystem D c E) :
    let M := AlgebraicClosure L
    let ι := algebraMap L M
    let F := (algebraicClosure E M).toSubfield
    ∃ W : Vars n → Derivation ℤ M M,
      (∀ i x, W i (ι x) = ι (D i x)) ∧ LineSystem W (ι ∘ c) F := by
  intro M ι F
  obtain ⟨W,hw,hc⟩ := commuting_extension (AlgebraicClosure L) h.comm
  refine ⟨W,hw,hc,?_,?_,?_,?_⟩
  · intro i j
    simp [ι,M,hw,h.coord,Pi.single_apply]
  · intro i
    exact (algebraicClosure E M).algebraMap_mem ⟨_,h.mem i⟩
  · intro i x hx
    exact mem_algebraicClosure_iff.mpr
      (algebraic_derivative (h.stable i) (hw i) (mem_algebraicClosure_iff.mp hx))
  · intro x hx
    apply mem_algebraicClosure_iff.mpr
    exact extended_constant_algebraic (K := E) (d := D) (Algebra.IsAlgebraic.isAlgebraic x)
      (fun r hr => ⟨⟨r,h.constants hr⟩,rfl⟩) hw hx

end LineSystem
end Ivrii.Formal
