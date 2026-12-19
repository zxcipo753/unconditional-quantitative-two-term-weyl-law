module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.FiniteSeparants

/-! # Generation of the entire differential ring from a finite core and free entries -/
@[expose] public section
noncomputable section
open Set Finsupp
namespace Ivrii.AppendixA.Diff
variable {σ ι F : Type} [LinearOrder σ] [LinearOrder ι] [Field F]

variable {v : Slot σ ι → F} {D : σ → Derivation ℤ F F} {a b : Slot σ ι}

variable {k : ℕ} {S : Set F}

theorem Separants.core_le (hs : Separants v k S) :
    core v k S ≤ (Subfield.closure (low v k)).toSubring := by
  apply Subring.closure_le.mpr
  rintro x (hx|⟨y,hy,rfl⟩)
  · exact Subfield.subset_closure hx
  exact Subfield.inv_mem _ (Subfield.subring_closure_le _ (hs.base hy))

theorem Separants.before (hs : Separants v k S) (ha : k < a.1.degree) :
    core v k S ≤ (Subfield.closure (earlier v a)).toSubring := by
  refine hs.core_le.trans ?_
  change Subfield.closure (low v k) ≤ Subfield.closure (earlier v a)
  apply Subfield.closure_mono
  rintro _ ⟨b,hb,rfl⟩
  exact earlier_self _ (key_lower (lt_of_le_of_lt hb ha))

theorem Separants.generates [Finite σ] [Finite ι] (hs : Separants v k S)
    {B : Subring F} (hb : core v k S ≤ B) (hf : ∀ b ∈ free v k, v b ∈ B) :
    ∀ a, v a ∈ B := by
  have hw : WellFounded (fun a b : Slot σ ι => key a < key b) :=
    InvImage.wf key wellFounded_lt
  intro a
  induction a using hw.induction with
  | h a ih =>
    by_cases ha : k < a.1.degree
    swap
    · exact hb (Subring.subset_closure (.inl ⟨a,le_of_not_gt ha,rfl⟩))
    by_cases hd : Dependent v a
    swap
    · exact hf a ⟨ha,hd⟩
    obtain ⟨s,ht,hn,_,he⟩ := hs.covers a ha hd
    have hle : Subring.closure (earlier v a) ≤ B := by
      apply Subring.closure_le.mpr
      rintro _ ⟨b,hb',rfl⟩
      exact ih b hb'
    have hinv : s⁻¹ ∈ B := hb (Subring.subset_closure (.inr ⟨s,ht,rfl⟩))
    simpa [hn] using B.mul_mem hinv (hle he)

theorem Separants.generated [Finite σ] [Finite ι] (hs : Separants v k S) :
    Subring.closure (range v) ≤ (Algebra.adjoin (core v k S) (v '' free v k)).toSubring := by
  apply Subring.closure_le.mpr
  rintro _ ⟨a,rfl⟩
  exact hs.generates (B := (Algebra.adjoin (core v k S) (v '' free v k)).toSubring)
    (fun x hx => (Algebra.adjoin (core v k S) (v '' free v k)).algebraMap_mem ⟨x,hx⟩)
    (fun _ h => Algebra.subset_adjoin (mem_image_of_mem v h)) a

end Ivrii.AppendixA.Diff
