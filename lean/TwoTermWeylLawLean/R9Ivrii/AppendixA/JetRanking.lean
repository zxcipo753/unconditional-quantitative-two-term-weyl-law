module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.RealSpecialization
public import TwoTermWeylLawLean.R9Ivrii.TaylorAgree
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.Data.Finsupp.PWO
public import Mathlib.Order.WellFoundedSet

/-! # An orderly ranking and finite sets of leaders for differential generators -/
@[expose] public section
noncomputable section
open Set Finsupp
namespace Ivrii.AppendixA.Diff
variable {σ ι F : Type}

abbrev Slot (σ ι : Type) := (σ →₀ ℕ) × ι
abbrev Key (σ ι : Type) := DegLex (σ →₀ ℕ) ×ₗ ι

def key (a : Slot σ ι) : Key σ ι := toLex (toDegLex a.1,a.2)

def move (a : Slot σ ι) (b : σ →₀ ℕ) : Slot σ ι := (a.1 + b,a.2)

theorem key_injective : Function.Injective (key (σ := σ) (ι := ι)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  simpa [key] using h

section
variable [LinearOrder σ] [LinearOrder ι]

theorem key_move {a b : Slot σ ι} (h : key a < key b) (c : σ →₀ ℕ) :
    key (move a c) < key (move b c) := by
  simp only [key,move,Prod.Lex.toLex_lt_toLex,toDegLex_add,
    add_lt_add_iff_right,add_left_inj] at h ⊢
  exact h

theorem key_order {a b : Slot σ ι} (h : key a < key b) : a.1.degree ≤ b.1.degree := by
  have ht : toDegLex a.1 ≤ toDegLex b.1 := by
    rcases Prod.Lex.toLex_lt_toLex.mp h with h|h
    · exact h.le
    exact h.1.le
  exact Finsupp.DegLex.monotone_degree ht

theorem key_lower {a b : Slot σ ι} (h : a.1.degree < b.1.degree) : key a < key b := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  exact .inl (Finsupp.DegLex.lt_iff.mpr (.inl h))

theorem key_succ (a : Slot σ ι) (j : σ) : key a < key (move a (single j 1)) := by
  apply key_lower
  simp [move]

end

theorem move_move (a : Slot σ ι) (b c : σ →₀ ℕ) :
    move (move a b) c = move a (b+c) := by simp [move,add_assoc]

variable [Finite σ] [Finite ι]

theorem finite_low (k : ℕ) : {a : Slot σ ι | a.1.degree ≤ k}.Finite :=
  ((Finsupp.finite_of_degree_le (σ := σ) k).prod (finite_univ (α := ι))).subset
    (fun _ ha => ⟨ha,mem_univ _⟩)

theorem leaders (P : Slot σ ι → Prop) :
    ∃ s : Set (Slot σ ι), s.Finite ∧ (∀ a ∈ s, P a) ∧
      ∀ b, P b → ∃ a ∈ s, ∃ c, b = move a c := by
  let L := fun i : ι => {x : σ →₀ ℕ | Minimal (fun y => P (y,i)) x}
  have hf (i : ι) : (L i).Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  refine ⟨⋃ i, (fun x => (x,i)) '' L i,finite_iUnion (fun i => (hf i).image _),?_,?_⟩
  · intro a ha
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    obtain ⟨x,hx,rfl⟩ := hi
    exact hx.1
  rintro ⟨y,i⟩ hy
  obtain ⟨x,hxy,hx⟩ := (isPWO_of_wellQuasiOrderedLE {v : σ →₀ ℕ | P (v,i)}).exists_le_minimal
    (a := y) hy
  exact ⟨(x,i),mem_iUnion.mpr ⟨i,⟨x,hx,rfl⟩⟩,y-x,by simp [move,add_tsub_cancel_of_le hxy]⟩

end Ivrii.AppendixA.Diff
