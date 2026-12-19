module
public import TwoTermWeylLawLean.R9Ivrii.SeriesHull

/-! ## Transport of algebraic spans by embeddings of an ambient or intermediate field -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal.NullArc

variable {I L M : Type} [Field L] [Field M] {E F : Subfield L} {G : Subfield M} {x : L}

theorem algebraic_image {f : L →+* M} (hf : ∀ t ∈ E, f t ∈ G)
    (hx : IsAlgebraic E x) : IsAlgebraic G (f x) := by
  let g : E →+* G := (f.comp E.subtype).codRestrict G (fun t => hf _ t.2)
  have he : (algebraMap G M).comp g = f.comp (algebraMap E L) := rfl
  obtain ⟨p,hp,hz⟩ := hx
  refine ⟨p.map g,Polynomial.map_ne_zero hp,?_⟩
  rw [aeval_def,eval₂_map,he,← hom_eval₂,← aeval_def,hz,map_zero]

theorem algebraic_restrict (hle : E ≤ F) (x : F) (hx : IsAlgebraic E (x : L)) :
    IsAlgebraic (E.comap F.subtype) x := by
  let H := E.comap F.subtype
  let g : E →+* H := (Subfield.inclusion hle).codRestrict H (fun t => t.2)
  have he : F.subtype.comp ((algebraMap H F).comp g) = algebraMap E L := rfl
  obtain ⟨p,hp,hz⟩ := hx
  refine ⟨p.map g,Polynomial.map_ne_zero hp,?_⟩
  apply F.subtype.injective
  rw [aeval_def,eval₂_map,hom_eval₂,he,← aeval_def,map_zero]
  exact hz

variable [Algebra ℝ L] [Algebra ℝ M] {u : I → L} {v : I → M}

theorem hull_image (f : L →ₐ[ℝ] M) {x : L} (hx : x ∈ hull u) : f x ∈ hull (f ∘ u) := by
  have ht : coords u ≤ (coords (f ∘ u)).comap f.toRingHom := by
    apply coords_le
    · intro r
      exact Subfield.mem_comap.mpr ((f.commutes r).symm ▸ real_coords (f ∘ u) r)
    · exact fun i => Subfield.mem_comap.mpr (in_coords _ i)
  exact mem_hull.mpr (algebraic_image (f := f.toRingHom) (fun _ h => ht h) (mem_hull.mp hx))

theorem hull_representative {f : hull u →+* M}
    (hr : ∀ r, f ⟨_,real_hull u r⟩ = algebraMap ℝ M r)
    (hv : ∀ i, f ⟨_,in_hull u i⟩ = v i) : coords v ≤ f.fieldRange ∧ f.fieldRange ≤ hull v := by
  refine ⟨coords_le (fun r => RingHom.mem_fieldRange.mpr ⟨_,hr r⟩)
    (fun i => RingHom.mem_fieldRange.mpr ⟨_,hv i⟩),?_⟩
  let J := ((coords v).comap f).map (hull u).subtype
  have hj : coords u ≤ J := by
    refine coords_le (fun r => Subfield.mem_map.mpr
      ⟨⟨_,real_hull u r⟩,Subfield.mem_comap.mpr ?_,rfl⟩)
      (fun i => Subfield.mem_map.mpr ⟨⟨_,in_hull u i⟩,Subfield.mem_comap.mpr ?_,rfl⟩)
    · rw [hr]; exact real_coords _ _
    · rw [hv]; exact in_coords _ _
  intro x hx
  obtain ⟨t,rfl⟩ := RingHom.mem_fieldRange.mp hx
  apply mem_hull.mpr
  apply algebraic_image (f := f) _ (algebraic_restrict (coords_hull u) t (mem_hull.mp t.2))
  intro z hz
  obtain ⟨w,hw,he⟩ := Subfield.mem_map.mp (hj (Subfield.mem_comap.mp hz))
  have he' : w = z := (hull u).subtype.injective he
  exact he' ▸ Subfield.mem_comap.mp hw

end Ivrii.Formal.NullArc
