module
public import TwoTermWeylLawLean.R9Ivrii.InfiniteRational
public import TwoTermWeylLawLean.R9Ivrii.RationalIntegrals

/-! ## Adjoining extra constants in a one-dimensional pencil

To compare two different heights it suffices to vary one slope and its
intercept. The constants for these two derivatives can be larger than the
original common constants. We control this base change explicitly. -/

@[expose] public section
noncomputable section
open Set Polynomial Submodule
namespace Ivrii.Formal

variable {L I : Type} [Field L] {K M F : Subfield L} {x y : L} {v : I → L}

theorem transcendental_from_powers (h : LinearIndependent K (fun n : ℕ => y ^ n)) :
    Transcendental K y := by
  rintro ⟨p,hp,he⟩
  rw [Polynomial.aeval_eq_sum_range] at he
  have hz := linearIndependent_iff'.mp h (Finset.range (p.natDegree + 1)) p.coeff
    (by simpa only [Algebra.smul_def] using he) p.natDegree
    (Finset.mem_range.mpr (Nat.lt_succ_self _))
  exact leadingCoeff_ne_zero.mpr hp (by rwa [← coeff_natDegree])

theorem powers_extend (hle : K ≤ M) (ht : Transcendental M y)
    (hx : Transcendental K x) (hm : x ∈ M) : Transcendental (insertRoot K y) x :=
  transcendental_from_powers (independent_height hle ht (independent_powers hx)
    (fun i => M.pow_mem hm i))

theorem subfield_independent (hle : K ≤ M) (h : LinearIndependent M v) :
    LinearIndependent K v := by
  apply linearIndependent_iff'.mpr
  intro s f hf j hj
  exact (Subfield.inclusion hle).injective
    ((linearIndependent_iff'.mp h s (Subfield.inclusion hle ∘ f) hf j hj).trans
      (map_zero (Subfield.inclusion hle)).symm)

theorem extend_by_constants (hle : K ≤ M) (ht : Transcendental M y)
    (C : Subfield L) (hC : ∀ {J : Type} {u : J → L}, LinearIndependent K u →
      (∀ j, u j ∈ C) → LinearIndependent (insertRoot M y) u) :
    Transcendental (generated M (C : Set L)) y := by
  obtain ⟨s,hs,he,hv⟩ := exists_linearIndependent K (C : Set L)
  let e : s → L := Subtype.val
  have hi : LinearIndependent (insertRoot M y) e := hC hv (fun j => hs j.2)
  apply transcendental_from_powers
  apply independent_generated (le_insertRoot M y) hi _ (independent_powers ht)
    (fun i => (insertRoot M y).pow_mem (root_mem M y) i)
  have hr : range e = s := Subtype.range_coe
  rw [hr,Algebra.adjoin_eq_span]
  have hl : Submonoid.closure (C : Set L) ≤ C.toSubring.toSubmonoid :=
    Submonoid.closure_le.mpr (Subset.refl _)
  apply span_le.mpr
  intro z hz
  let _ : Algebra K M := (Subfield.inclusion hle).toAlgebra
  let _ : IsScalarTower K M L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hsub : span K s ≤ (span M s).restrictScalars K := by
    apply span_le.mpr
    exact subset_span
  apply hsub
  rw [he]
  exact subset_span (hl hz : z ∈ (C : Set L))

end Ivrii.Formal
