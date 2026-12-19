module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.ProlongEquation

/-! # Finitely many denominators suffice for every dependent derivative above a fixed order -/
@[expose] public section
noncomputable section
open Set Finsupp
namespace Ivrii.AppendixA.Diff
variable {σ ι F : Type} [LinearOrder σ] [LinearOrder ι] [Field F]

variable {v : Slot σ ι → F} {D : σ → Derivation ℤ F F} {a b : Slot σ ι}

def low (v : Slot σ ι → F) (k : ℕ) : Set F :=
  v '' {a | a.1.degree ≤ k}

def free (v : Slot σ ι → F) (k : ℕ) : Set (Slot σ ι) :=
  {a | k < a.1.degree ∧ ¬ Dependent v a}

def core (v : Slot σ ι → F) (k : ℕ) (S : Set F) : Subring F :=
  Subring.closure (low v k ∪ (fun x => x⁻¹) '' S)

structure Separants (v : Slot σ ι → F) (k : ℕ) (S : Set F) : Prop where
  finite : S.Finite
  base : S ⊆ Subring.closure (low v k)
  covers : ∀ a : Slot σ ι, k < a.1.degree → Dependent v a → ∃ s ∈ S, s ≠ 0 ∧ LinearEntry v a s

variable [Finite σ] [Finite ι]

theorem Prolongs.finite_separants [CharZero F] (h : Prolongs D v) (r : ℕ) :
    ∃ k, r ≤ k ∧ ∃ S, Separants v k S := by
  obtain ⟨L,hL,hd,hl⟩ := leaders (Dependent v)
  obtain ⟨m,hm⟩ := (hL.image (fun a => a.1.degree)).bddAbove
  have hb (a : L) : a.val.1.degree ≤ m := hm (mem_image_of_mem _ a.2)
  let _ : Finite L := hL
  let k := m + 1 + r
  choose s hs hn he using fun (u : L × σ) => h.equation (hd _ u.1.2) u.2
  refine ⟨k,by unfold k; omega,range s,finite_range _,?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    refine Subring.closure_mono ?_ (hs u)
    rintro _ ⟨a,ha,rfl⟩
    have ht := key_order ha
    simp only [move,map_add,degree_single] at ht
    exact ⟨a,show a.1.degree ≤ k by unfold k; have := hb u.1; omega,rfl⟩
  intro a ha ha'
  obtain ⟨b,hb',c,rfl⟩ := hl a ha'
  rcases offset_cases c with rfl|⟨j,d,rfl⟩
  · have hz := hb ⟨b,hb'⟩
    change b.1.degree ≤ m at hz
    simp [move,k] at ha
    omega
  let u : L × σ := (⟨b,hb'⟩,j)
  refine ⟨s u,mem_range_self _,hn u,?_⟩
  rw [← move_move]
  exact LinearEntry.prolong ⟨hs u,he u⟩ h d

end Ivrii.AppendixA.Diff
