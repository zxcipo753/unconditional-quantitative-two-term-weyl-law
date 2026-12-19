module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.ScaleTaylor

/-! # Maximal subfields of the moderate ring -/
@[expose] public section
noncomputable section
open Polynomial Filter Set
namespace Ivrii.AppendixA.Diff
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Scale
variable {s : Scale K} {A : Subfield K} {x y : K}

theorem maximal_inside (h : s.Inside A) :
    ∃ B : Subfield K, Maximal s.Inside B := by
  suffices h' : ∀ c ⊆ {B : Subfield K | s.Inside B}, IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ ub, s.Inside ub ∧ ∀ z ∈ c, z ≤ ub by
    obtain ⟨B,_,hB⟩ := zorn_le_nonempty₀ {B : Subfield K | s.Inside B} h' A h
    exact ⟨B,hB⟩
  intro c hc hd y hy
  refine ⟨sSup c,?_,fun z hz => le_sSup hz⟩
  intro x hx
  obtain ⟨C,hC,hx⟩ := (Subfield.mem_sSup_of_directedOn ⟨y,hy⟩ hd.directedOn).mp hx
  exact hc hC x hx

theorem maximal_adjoin (h : Maximal s.Inside A) (hx : x ∈ s.modr)
    (hp : ∀ p : A[X], s.Tiny (aeval x p) → aeval x p = 0) : x ∈ A := by
  let B := IntermediateField.adjoin A ({x} : Set K)
  have hb : s.Inside B.toSubfield := by
    intro z hz
    obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff A z (α := x)).mp hz
    rw [div_eq_mul_inv]
    apply s.modr.mul_mem (h.1.eval hx p)
    by_cases hq : s.Tiny (aeval x q)
    · rw [hp q hq,inv_zero]; exact s.modr.zero_mem
    exact inv_mem hq
  have he : A ≤ B.toSubfield := fun z hz => B.algebraMap_mem ⟨z,hz⟩
  exact h.2 hb he (IntermediateField.mem_adjoin_simple_self A x)

end Scale
end Ivrii.AppendixA.Diff
