module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.SeparantGeneration

/-! # Independence of the remaining derivatives over the localized core -/
@[expose] public section
noncomputable section
open Set Finsupp
namespace Ivrii.AppendixA.Diff
variable {σ ι F : Type} [LinearOrder σ] [LinearOrder ι] [Field F]

variable {v : Slot σ ι → F} {D : σ → Derivation ℤ F F} {a b : Slot σ ι}

variable {k : ℕ} {S : Set F}
open Polynomial

theorem shrink_base {R : Type} [CommRing R] [Algebra R F]
    (B : Subalgebra R F) (K : Subfield F) (h : ∀ x ∈ B, x ∈ K)
    {x : F} (hx : Transcendental K x) : Transcendental B x := by
  rintro ⟨p,hp,he⟩
  let f := B.val.toRingHom.codRestrict K (fun a => h _ a.2)
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun a : K => (a : F)) he)
  apply hx
  refine ⟨p.map f,Polynomial.map_ne_zero_iff hi |>.mpr hp,?_⟩
  rw [aeval_def,← eval_map,Polynomial.map_map]
  exact (eval_map _ _).trans he

theorem Separants.transcends (hs : Separants v k S) (ha : a ∈ free v k)
    {A : Set F} (hA : A ⊆ earlier v a) :
    Transcendental (Algebra.adjoin (core v k S) A) (v a) := by
  apply shrink_base _ (Subfield.closure (earlier v a)) _ ha.2
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Subfield.subset_closure (hA hx)
  | algebraMap x => exact hs.before ha.1 x.2
  | add _ _ _ _ ih ij => exact Subfield.add_mem _ ih ij
  | mul _ _ _ _ ih ij => exact Subfield.mul_mem _ ih ij

theorem Separants.independent (hs : Separants v k S) :
    AlgebraicIndepOn (core v k S) v (free v k) := by
  classical
  let w := fun i : free v k => v i.val
  suffices h : ∀ t : Finset (free v k), AlgebraicIndepOn (core v k S) w (t : Set (free v k)) by
    apply algebraicIndependent_of_finite_type
    intro t ht
    have h' := h ht.toFinset
    rw [ht.coe_toFinset] at h'
    exact h'
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl|ht
    · rw [Finset.coe_empty]
      exact algebraicIndependent_empty_type_iff.mpr (fun _ _ h => Subtype.ext h)
    obtain ⟨i,hi,hmax⟩ := t.exists_max_image (fun i => key i.val) ht
    have h₀ := ih _ (Finset.erase_ssubset hi)
    have ht' : (t : Set (free v k)) = insert i ((t.erase i : Finset _) : Set (free v k)) := by
      rw [← Finset.coe_insert,Finset.insert_erase hi]
    rw [ht']
    apply h₀.insert
    apply hs.transcends i.2
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨hj',hj''⟩ := Finset.mem_erase.mp hj
    exact earlier_self _ (lt_of_le_of_ne (hmax j hj'')
      (fun he => hj' (Subtype.ext (key_injective he))))

end Ivrii.AppendixA.Diff
