module
public import TwoTermWeylLawLean.R9Ivrii.FourReduction

/-! ## Finite-order detection for five collisions with two plane or nonalgebraic impacts -/

public section
noncomputable section
open scoped ContDiff
open Set
namespace Ivrii
open Formal

theorem five_pair : ∀ x y : Fin 5, x ≠ y → ∃ a b : Fin 5,
    a ≠ b ∧ a.val ≠ cycleIndex 5 b.val 1 ∧
    ∀ i : Fin 5, i ≠ a → i ≠ b → i.val ≠ cycleIndex 5 b.val 1 → i = x ∨ i = y := by
  decide

theorem detected_five_free {n x y : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}
    (hn : 1 ≤ n) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω 5)
    (hx : x < 5) (hy : y < 5) (hne : x ≠ y)
    (hf : ∀ i, i = x ∨ i = y → NonalgebraicPatch Ω (pos ((B Ω)^[i+1] z)) ∨
      PlanePatch Ω (pos ((B Ω)^[i+1] z))) :
    ∃ t, Detected Ω 5 z t := by
  obtain ⟨a,b,hab,ha,hi⟩ := five_pair ⟨x,hx⟩ ⟨y,hy⟩ (fun h => hne (congrArg Fin.val h))
  apply detected_adjacent_three hn h hz a.isLt b.isLt (fun h => hab (Fin.ext h)) ha
  intro i hle h1 h2 h3
  apply hf
  exact (hi ⟨i,hle⟩ (fun h => h1 (congrArg Fin.val h))
    (fun h => h2 (congrArg Fin.val h)) h3).imp
      (congrArg Fin.val) (congrArg Fin.val)

end Ivrii
