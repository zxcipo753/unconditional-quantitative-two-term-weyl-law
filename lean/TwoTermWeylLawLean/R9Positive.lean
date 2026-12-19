module
public import TwoTermWeylLawLean.R9Restrict
public import TwoTermWeylLawLean.R9FiniteData
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.PositiveRoot

@[expose] public section
noncomputable section
open MvPowerSeries Matrix Ivrii.Formal
namespace Weyl.Jet.Bridge
variable {n q : ℕ} {K : Type} [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Ivrii.AppendixA.Diff

/-- A positive differential cycle over the hyperreals has a positive
real formal specialization, with full incoming rank and every turn nonzero. -/
theorem descend (P : Cycle ℝ* n q) (hq : 0 < q) : Nonempty (Cycle ℝ n q) := by
  choose r hr using fun i : Fin q => positive_root (P.positive i i.isLt)
  obtain ⟨T,a,h⟩ := choose_point P r hr
  refine ⟨⟨fun i => T.m ∘ a.p i, fun i => T.m ∘ a.u i, fun i => T.m (a.t i),
    a.jacobian hq,a.unit,a.line,a.tangent,a.turn,h,?_,?_⟩⟩
  · have he : a.p q = a.p 0 := by
      apply Function.Injective.comp_left T.B.subtype_injective
      dsimp only
      rw [a.pos _ le_rfl,a.pos _ (Nat.zero_le _),P.closeP]
    rw [he]
  have he : a.u q = a.u 0 := by
    apply Function.Injective.comp_left T.B.subtype_injective
    dsimp only
    rw [a.vel _ le_rfl,a.vel _ (Nat.zero_le _),P.closeU]
  rw [he]

theorem real_cycle (hq : 0 < q) (hn : ¬ (failures (n+1) q).Nonempty) :
    Nonempty (Cycle ℝ n q) :=
  (hypercycle hq hn).elim fun p => descend p hq

end Weyl.Jet.Bridge
