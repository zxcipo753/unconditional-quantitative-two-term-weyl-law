module
public import TwoTermWeylLawLean.R9Ivrii.TangentBase

/-! ## Relative algebraicity is retained under transport of the background -/

public section
noncomputable section
open Set
namespace Ivrii.Formal.RayPlane.Ground

variable {L M : Type} [Field L] [Field M] {R : RayPlane L} {E : Subfield L}
    {h : R.Ground E} {S : Set E} {F : Subfield M} {f : E →+* M}

theorem Spans.algebraic (hs : h.Spans S)
    (hc : ∀ r, f (h.incl r) ∈ F) (ha : f h.a ∈ F) (hb : f h.b ∈ F)
    (hm : ∀ s ∈ S, f s ∈ F) (x : E) : IsAlgebraic F (f x) := by
  let H := (F.comap f).map E.subtype
  have hl : R.line ≤ H := by
    apply line_le
    · intro z hz
      exact Subfield.mem_map.mpr ⟨h.incl ⟨z,hz⟩,Subfield.mem_comap.mpr (hc _),rfl⟩
    · exact Subfield.mem_map.mpr ⟨h.a,Subfield.mem_comap.mpr ha,rfl⟩
    · exact Subfield.mem_map.mpr ⟨h.b,Subfield.mem_comap.mpr hb,rfl⟩
  let _ := (Subfield.inclusion h.le).toAlgebra
  let U := IntermediateField.adjoin R.line S
  have hu : U.toSubfield ≤ F.comap f := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨r,rfl⟩
      obtain ⟨v,hv,hv'⟩ := Subfield.mem_map.mp (hl r.2)
      exact E.subtype.injective (show E.subtype v = E.subtype (algebraMap R.line E r)
        from hv') ▸ hv
    · exact fun s hv => Subfield.mem_comap.mpr (hm s hv)
  let _ : Algebra.IsAlgebraic U E := hs
  let g : U →+* F := (f.comp U.val.toRingHom).codRestrict F
    (fun z => Subfield.mem_comap.mp (hu z.2))
  exact IsAlgebraic.ringHom_of_comp_eq g f (Algebra.IsAlgebraic.isAlgebraic x) g.injective rfl

theorem operators (h : R.Ground E) :
    ∃ A B : Derivation ℤ E E, (∀ x : E, (A x : L) = R.A x) ∧
      (∀ x : E, (B x : L) = R.B x) ∧ (∀ x, A (B x) = B (A x)) ∧
      A h.a = 1 ∧ B h.b = 1 ∧ A h.b = 0 ∧ B h.a = 0 ∧
      ∀ r, A (h.incl r) = 0 ∧ B (h.incl r) = 0 := by
  obtain ⟨A,hA⟩ := restrict_derivation R.A h.left
  obtain ⟨B,hB⟩ := restrict_derivation R.B h.right
  refine ⟨A,B,hA,hB,fun x => Subtype.ext ?_,Subtype.ext ((hA h.a).trans R.Aa),
    Subtype.ext ((hB h.b).trans R.Bb),Subtype.ext ((hA h.b).trans R.Ab),
    Subtype.ext ((hB h.a).trans R.Ba),fun r => ?_⟩
  · rw [hA,hB,hB,hA,R.commute]
  · exact ⟨Subtype.ext ((hA (h.incl r)).trans (r.2.1 ())),
      Subtype.ext ((hB (h.incl r)).trans (r.2.2 ()))⟩

end Ivrii.Formal.RayPlane.Ground
