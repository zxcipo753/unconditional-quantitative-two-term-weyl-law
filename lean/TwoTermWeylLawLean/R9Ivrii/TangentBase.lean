module
public import TwoTermWeylLawLean.R9Ivrii.GenericEmbedding

/-! ## A generic copy of the background field at the tangent line -/

@[expose] public section
noncomputable section
open Set
namespace Ivrii.Formal.RayPlane

variable {L : Type} [Field L] {R : RayPlane L} {E : Subfield L} {y : L}

def coords (R : RayPlane L) : Unit ⊕ Unit → L :=
  Sum.elim (fun _ => R.b) (fun _ => R.a)

def line (R : RayPlane L) := generated R.consts (range R.coords)

theorem line_le {F : Subfield L} (hc : R.consts ≤ F) (ha : R.a ∈ F) (hb : R.b ∈ F) :
    R.line ≤ F := by
  apply generated_le hc
  rintro _ ⟨(_|_),rfl⟩
  · exact hb
  · exact ha

theorem line_independent [CharZero L] (R : RayPlane L) :
    AlgebraicIndependent R.consts R.coords := by
  apply pair_independence
  · intro ha
    exact one_ne_zero (R.Aa.symm.trans (algebraic_is_constant ha R.A (fun z => z.2.1 ())))
  · have hz : insertRoot R.consts R.a ≤ stationary (fun _ : Unit => R.B) :=
      insertRoot_le inf_le_right (fun _ => R.Ba)
    intro hb
    exact one_ne_zero (R.Bb.symm.trans (algebraic_is_constant hb R.B (fun z => hz z.2 ())))

theorem tangent_rename [CharZero L] (hy : R.D y y = 0) (hb : R.B y ≠ 0)
    (hx : Transcendental (insertRoot R.consts y) (R.x y)) :
    ∃ f : R.line →+* L,
      (∀ r : R.consts, f ⟨r,le_generated _ _ r.2⟩ = r) ∧
      f ⟨R.a,generated_mem R.consts (mem_range_self (f := R.coords) (.inr ()))⟩ = R.slope y ∧
      f ⟨R.b,generated_mem R.consts (mem_range_self (f := R.coords) (.inl ()))⟩ = R.offset y := by
  obtain ⟨ht,hu⟩ := tangent_generic hy hb hx
  obtain ⟨f,hf⟩ := rational_rename R.line_independent (pair_independence ht hu)
  exact ⟨f.toRingHom,fun r => f.commutes r,hf (.inr ()),hf (.inl ())⟩

structure Ground (R : RayPlane L) (E : Subfield L) : Prop extends R.Base E where
  contains : R.consts ≤ E

namespace Ground

theorem le (h : R.Ground E) : R.line ≤ E := line_le h.contains h.a_mem h.b_mem

def a (h : R.Ground E) : E := ⟨R.a,h.a_mem⟩
def b (h : R.Ground E) : E := ⟨R.b,h.b_mem⟩
def incl (h : R.Ground E) : R.consts →+* E := Subfield.inclusion h.contains

def Spans (h : R.Ground E) (S : Set E) : Prop :=
  let _ := (Subfield.inclusion h.le).toAlgebra
  Algebra.IsAlgebraic (IntermediateField.adjoin R.line S) E

theorem residue [CharZero L] (h : R.Ground E) (hy : R.D y y = 0) (hb : R.B y ≠ 0)
    (ht : Transcendental E y) :
    ∃ (M : Type) (_ : Field M) (_ : CharZero M) (ι : L →+* M) (ψ : E →+* M) (S : Set E),
      (∀ r, ψ (h.incl r) = ι (r : L)) ∧ ψ h.a = ι (R.slope y) ∧ ψ h.b = ι (R.offset y) ∧
      AlgebraicIndependent ι.fieldRange (fun i : S => ψ i.val) ∧ h.Spans S := by
  have hl : R.consts ≤ E ⊓ stationary (fun _ : Unit => R.B) := le_inf h.contains inf_le_right
  have hx : Transcendental (insertRoot R.consts y) (R.x y) :=
    fun ha => intercept_free h.toBase ht (algebraic_mono
      (insertRoot_le (hl.trans (le_insertRoot _ _)) (root_mem _ _)) ha)
  obtain ⟨j,hc,ha,hu⟩ := tangent_rename hy hb hx
  obtain ⟨M,hm,hz,ι,ψ,S,he,hi,hs⟩ := free_embedding h.le j
  exact ⟨M,hm,hz,ι,ψ,S,fun r => (he ⟨r,le_generated _ _ r.2⟩).trans (congrArg ι (hc r)),
    (he ⟨_,generated_mem _ (mem_range_self (f := R.coords) (.inr ()))⟩).trans (congrArg ι ha),
    (he ⟨_,generated_mem _ (mem_range_self (f := R.coords) (.inl ()))⟩).trans (congrArg ι hu),
    hi,hs⟩

end Ground
end Ivrii.Formal.RayPlane
