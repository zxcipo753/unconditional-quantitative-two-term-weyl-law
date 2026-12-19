module
public import TwoTermWeylLawLean.R9Ivrii.TwoRequired

/-! ## Changing the starting collision of a positive formal cycle -/

@[expose] public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q r i : ℕ} {P : Path n}

def cycleIndex (q r i : ℕ) := if r+i < q then r+i else r+i-q

theorem cycleIndex_lt (hr : r < q) (hi : i ≤ q) : cycleIndex q r i < q := by
  unfold cycleIndex
  split <;> omega

theorem cycleIndex_next {α : Type} {f : ℕ → α} (he : f q = f 0) :
    f (cycleIndex q r (i+1)) = f (cycleIndex q r i + 1) := by
  unfold cycleIndex
  split_ifs with h1 h2 h3
  · rfl
  · omega
  · rw [show r+(i+1)-q = 0 by omega,show r+i+1 = q by omega,he]
  · exact congrArg f (by omega)

def Path.roll (P : Path n) (q r : ℕ) : Path n where
  p := P.p ∘ cycleIndex q r
  u := P.u ∘ cycleIndex q r
  graph := P.graph ∘ cycleIndex q r
  travel := P.travel ∘ cycleIndex q r

theorem Valid.roll (h : Valid q P) (hr : r < q) (hp : P.p q = P.p 0) (hu : P.u q = P.u 0) :
    Valid q (P.roll q r) := by
  refine ⟨h.full_at _ (cycleIndex_lt hr (Nat.zero_le q)).le,
    fun i hi => h.unit _ (cycleIndex_lt hr hi).le,?_,?_,?_,?_⟩
  · intro i hi
    simp only [Path.roll,Function.comp_apply,cycleIndex_next hp]
    exact h.line _ (cycleIndex_lt hr hi.le)
  · intro i hi
    simp only [Path.roll,Function.comp_apply,cycleIndex_next hp]
    exact h.incidence _ (cycleIndex_lt hr hi.le)
  · intro i hi
    simp only [Path.roll,Function.comp_apply,cycleIndex_next hp]
    exact h.transverse _ (cycleIndex_lt hr hi.le)
  · intro i hi
    simp only [Path.roll,Function.comp_apply,cycleIndex_next hp,cycleIndex_next hu]
    exact h.reflection _ (cycleIndex_lt hr hi.le)

theorem roll_closes (P : Path n) (hr : r < q) :
    (P.roll q r).p q = (P.roll q r).p 0 ∧ (P.roll q r).u q = (P.roll q r).u 0 := by
  have he : cycleIndex q r q = cycleIndex q r 0 := by simp [cycleIndex,hr]
  simp only [Path.roll,Function.comp_apply,he,and_self]

end Ivrii.Formal
