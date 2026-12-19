module
public import TwoTermWeylLawLean.R9HyperCycle
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.SeriesRealPoints

@[expose] public section
noncomputable section
open MvPowerSeries Matrix Ivrii.Formal
namespace Weyl.Jet.Bridge
variable {n q : ℕ} {K : Type} [_root_.Field K]

open Ivrii.AppendixA.Diff Set

/-- Subrings containing the finitely many generators also contain
the entire marked Jacobian. -/
def delta (T : Realization (Vars n) K) (i : Vars n) (x : T.B) : T.B :=
  ⟨pderiv i x.val,T.closed i x x.2⟩

theorem jac_map (T : Realization (Vars n) K) (p u : Axis n → T.B) :
    ∃ g : T.B, T.B.subtype g = gram (jac (T.B.subtype ∘ p) (T.B.subtype ∘ u)) ∧
      T.m g = gram (jac (T.m ∘ p) (T.m ∘ u)) := by
  let M : Matrix (Idx n) (Vars n) T.B :=
    Matrix.of fun i j => delta T j (Sum.elim p u i)
  refine ⟨gram M,?_,?_⟩
  · rw [gram_map]
    apply congrArg gram
    ext i j : 1
    cases i <;> rfl
  rw [gram_map]
  apply congrArg gram
  ext i j : 1
  cases i with
  | inl i => exact (T.deriv j (p i)).symm
  | inr i => exact (T.deriv j (u i)).symm

abbrev Model (n : ℕ) := Realization (Vars n) ℝ*

def tests (P : Cycle ℝ* n q) : Set (Ambient n) :=
  {gram (jac (P.p 1) (P.u 0))} ∪
  range (fun i : Fin q => P.u i ⬝ᵥ (P.u i - P.u (i.val+1)))

theorem test_nonzero (P : Cycle ℝ* n q) {x} (hx : x ∈ tests P) : x ≠ 0 := by
  suffices constantCoeff x ≠ 0 from fun he => this (by rw [he,map_zero])
  rcases hx with (h|⟨i,rfl⟩)
  · rw [Set.mem_singleton_iff] at h
    exact h.symm ▸ P.rank
  exact P.turn _ i.isLt

structure Descent (P : Cycle ℝ* n q) (T : Model n) where
  p : ℕ → Axis n → T.B
  u : ℕ → Axis n → T.B
  t : ℕ → T.B
  pos : ∀ i ≤ q, T.B.subtype ∘ p i = P.p i
  vel : ∀ i ≤ q, T.B.subtype ∘ u i = P.u i
  travel : ∀ i < q, T.B.subtype (t i) = P.t i
  nz : ∀ g : T.B, T.B.subtype g ∈ tests P → constantCoeff (T.m g) ≠ 0

end Weyl.Jet.Bridge
