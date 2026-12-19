module
public import TwoTermWeylLawLean.R9Ivrii.UniqueNonalg

/-! ## Disjointness preserves transcendence over every intermediate field -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {L I : Type} [Field L] {K E F : Subfield L} {y : L} {S : Set L}

theorem algebraic_below_closure (he : ∀ x ∈ E, IsAlgebraic K x)
    (hy : IsAlgebraic E y) : IsAlgebraic K y := by
  let D := (algebraicClosure K L).toSubfield
  have hk : K ≤ D := fun _ hx => (algebraicClosure K L).algebraMap_mem ⟨_,hx⟩
  have hd : E ≤ D := fun _ hx => mem_algebraicClosure_iff.mpr (he _ hx)
  exact (algebraic_over_subfield hk (fun _ hx => mem_algebraicClosure_iff.mp hx) _).mp
    (algebraic_mono hd hy)

theorem independent_with_one {a : I → L} :
    AlgebraicIndependent K (Sum.elim (fun _ : Unit => y) a) ↔
      AlgebraicIndependent K a ∧ Transcendental (generated K (range a)) y := by
  rw [AlgebraicIndependent.sumElim_iff,algebraicIndependent_unique_type_iff (ι := Unit)]
  exact and_congr_right fun _ => not_congr algebraic_adjoin_iff

theorem disjoint_transfer {H : IntermediateField K L}
    (hke : K ≤ E) (hef : E ≤ F) (hd : (overBase (hke.trans hef)).LinearDisjoint H)
    (hy : y ∈ F) (ht : Transcendental E y) :
    Transcendental (generated E (H : Set L)) y := by
  obtain ⟨B,hB⟩ := (AlgebraicIndependent.matroid K L).exists_isBasis (E : Set L) (by simp)
  obtain ⟨hi,hbe,ha⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  let a := (Subtype.val : B → L)
  have hr : range a = B := Subtype.range_coe
  have hb : generated K (range a) ≤ E := generated_le hke (hr.symm ▸ hbe)
  have h0 : AlgebraicIndependent K (Sum.elim (fun _ : Unit => y) a) :=
    independent_with_one.mpr ⟨hi,fun h => ht (algebraic_mono hb h)⟩
  have h1 := disjoint_independent hd h0 (by
    rintro (_|b)
    · exact hy
    · exact hef (hbe b.2))
  have ht' := (independent_with_one.mp h1).2
  rw [hr] at ht'
  let M := generated H.toSubfield B
  have hhm : H.toSubfield ≤ M := le_generated _ _
  have hkm : generated K B ≤ M := generated_le
    ((show K ≤ H.toSubfield from fun _ hx => H.algebraMap_mem ⟨_,hx⟩).trans hhm)
    (fun _ hx => generated_mem _ hx)
  let D := (algebraicClosure M L).toSubfield
  have hm : M ≤ D := fun _ hx => (algebraicClosure M L).algebraMap_mem ⟨_,hx⟩
  have he : E ≤ D := fun x hx => mem_algebraicClosure_iff.mpr
    (algebraic_mono hkm (algebraic_adjoin_iff.mp (ha x hx)))
  have hl : generated E (H : Set L) ≤ D := generated_le he (hhm.trans hm)
  exact fun h => ht' (algebraic_below_closure (fun _ hx =>
    mem_algebraicClosure_iff.mp (hl hx)) h)

end Ivrii.Formal
