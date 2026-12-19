module
public import TwoTermWeylLawLean.R9Ivrii.AlternatingFive

/-! # Signed formal identities through eight contacts -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

theorem Striped.impossible (h : Striped P g) (hn : 1 ≤ n) : False := by
  obtain ⟨_,_,_,h3,h4,h5,h6,h7⟩ := h.parity hn
  exact alternating_five_exclude (h.valid.suffix (by decide : 3+5 ≤ 8)) (h.recovery hn)
    (h.high hn 3 (by decide) h3) h4 (h.high hn 5 (by decide) h5) h6
    (h.high hn 7 (by decide) h7)

theorem formal_eight (hn : 1 ≤ n) (h : Valid 8 P) (hi : IdentityOnLines 8 P g) :
    action 8 P g = 0 := by
  by_contra he
  have hh : Eight P g := ⟨h,hi,he⟩
  obtain ⟨i,hil,hf⟩ := hh.free hn
  obtain ⟨Q,hQ,hq⟩ := hh.shift i
  exact Striped.impossible ⟨hQ,(hq 0 (by decide)).mpr (by rwa [Nat.add_zero,Nat.mod_eq_of_lt hil])⟩ hn

theorem formal_upto_eight (hn : 1 ≤ n) (hq : q ≤ 8) (h : Valid q P)
    (hi : IdentityOnLines q P g) : action q P g = 0 := by
  rcases (show q ≤ 7 ∨ q = 8 by omega) with hq'|rfl
  · exact formal_upto_seven hn hq' h hi
  · exact formal_eight hn h hi

end Ivrii.Formal
