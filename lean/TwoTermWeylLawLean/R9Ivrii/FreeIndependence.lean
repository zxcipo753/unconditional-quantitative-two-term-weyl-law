module
public import TwoTermWeylLawLean.R9Ivrii.ClearGenerated
public import Mathlib.Algebra.Polynomial.Basis

/-! ## Independence through a transcendental step and through differential constants -/

public section
noncomputable section
open Set Submodule Polynomial
namespace Ivrii.Formal

variable {L I J : Type} [Field L] {K M : Subfield L} {y : L} {v : J → L}
    {D : I → Derivation ℤ L L}

theorem independent_powers (ht : Transcendental M y) :
    LinearIndependent M (fun n : ℕ => y^n) := by
  have h := (basisMonomials M).linearIndependent.map' (aeval y).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))
  simpa only [coe_basisMonomials,Function.comp_def,AlgHom.toLinearMap_apply,
    aeval_monomial,map_one,one_mul] using h

theorem independent_height (hle : K ≤ M) (ht : Transcendental M y)
    (hv : LinearIndependent K v) (hm : ∀ i, v i ∈ M) :
    LinearIndependent (insertRoot K y) v := by
  apply independent_generated (S := {y}) hle (independent_powers ht) _ hv hm
  rw [Algebra.adjoin_eq_span]
  exact span_mono fun _ hx => Submonoid.mem_closure_singleton.mp hx

theorem independent_extension (hle : K ≤ M) (hd : DiffClosed D M)
    (h0 : ∀ x ∈ M, (∀ i, D i x = 0) → x ∈ K)
    (hv : LinearIndependent K v) (hm : ∀ i, v i ∈ M) :
    LinearIndependent (generated K (stationary D : Set L)) v := by
  obtain ⟨s,hs,he,hv'⟩ := exists_linearIndependent K (stationary D : Set L)
  let e : s → L := Subtype.val
  have hi : LinearIndependent M e := independent_constants hv' hd (fun j => hs j.2) h0
  apply independent_generated hle hi _ hv hm
  have hr : range e = s := Subtype.range_coe
  rw [hr,he,Algebra.adjoin_eq_span]
  have hl : Submonoid.closure (stationary D : Set L) ≤
      (stationary D).toSubring.toSubmonoid := Submonoid.closure_le.mpr (Subset.refl _)
  exact span_mono (show (Submonoid.closure (stationary D : Set L) : Set L) ⊆
    (stationary D : Set L) from hl)

theorem free_independent (hle : K ≤ M) (ht : Transcendental M y)
    (hd : DiffClosed D (insertRoot M y))
    (h0 : ∀ x ∈ insertRoot M y, (∀ i, D i x = 0) → x ∈ insertRoot K y)
    (hv : LinearIndependent K v) (hm : ∀ i, v i ∈ M) :
    LinearIndependent (generated (insertRoot K y) (stationary D : Set L)) v :=
  independent_extension (insertRoot_le (hle.trans (le_insertRoot _ _)) (root_mem _ _)) hd h0
    (independent_height hle ht hv hm) (fun i => le_insertRoot _ _ (hm i))

end Ivrii.Formal
