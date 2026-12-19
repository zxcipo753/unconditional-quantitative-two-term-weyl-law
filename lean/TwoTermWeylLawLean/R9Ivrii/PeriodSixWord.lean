module
public import TwoTermWeylLawLean.R9Ivrii.ActionSplit

/-! # Six signed reflections with arbitrary final Euclidean motion -/
public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)


theorem formal_six (hn : 1 ≤ n) (hv : Valid 6 P) (hi : IdentityOnLines 6 P g) :
    action 6 P g = 0 := by
  by_contra he
  have h : Six P g := ⟨hv,hi,he⟩
  have ha := h.algebraic hn
  have hr : ∀ i < 3, ¬ PlaneOrNonalgebraic ((P.suffix 3).graph i)
      ((P.suffix 3).p (i+1)) := fun i hi => ha (3+i) (by omega)
  rcases split_recovery (r := 3) (s := 3) hv hi he
    (fun i hi h' => hr i hi (.inl h')) with ⟨e,b,hs,hx⟩|⟨e,b,hs,hx⟩
  · refine three_algebraic_exclude hn (hv.prefix (by decide : 3 ≤ 6)).back hs ?_ hx
    intro i hi
    rw [P.back_contact hi]
    exact ha _ (by omega)
  · exact three_algebraic_exclude hn (hv.suffix (by decide : 3+3 ≤ 6)) hs hr hx

theorem formal_upto_six (hn : 1 ≤ n) (hq : q ≤ 6) (h : Valid q P)
    (hi : IdentityOnLines q P g) : action q P g = 0 := by
  rcases (show q ≤ 5 ∨ q = 6 by omega) with hq'|rfl
  · exact formal_upto_five hn hq' h hi
  · exact formal_six hn h hi

end Ivrii.Formal
