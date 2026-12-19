module
public import TwoTermWeylLawLean.R8Focus
public import TwoTermWeylLawLean.R8TwoFlights

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

/-- Removing any two edges cannot eliminate all the transcendental flights. -/
theorem three_flights [IsDomain A] [CharZero A] (hj : Function.Injective j)
    (hd : 2 ≤ d) (hq : 3 ≤ q) {a b : ℕ} (ha : a ∈ Icc 1 q) (hb : b ∈ Icc 1 q) :
    ∃ i ∈ Icc 1 q, i ≠ a ∧ i ≠ b ∧ Transcendental (p.angular j i) (p.l i) := by
  let k := if (if a=q then 1 else a+1) = b then b else a
  have hk : k ∈ Icc 1 q := by unfold k; split_ifs <;> assumption
  obtain ⟨i,hi,hne,hl⟩ := p.live_away hd hk
  have ht := p.both_incident j hj (by omega) hi hl
  by_cases h : i ≠ a ∧ i ≠ b
  · exact ⟨i,hi,h.1,h.2,ht i (Or.inl rfl)⟩
  let r := if i=1 then q else i-1
  have hi₁ := hi.1
  have hi₂ := hi.2
  have ha₁ := ha.1
  have ha₂ := ha.2
  have hb₁ := hb.1
  have hb₂ := hb.2
  have hr : r ∈ Icc 1 q := by unfold r; split <;> constructor <;> omega
  have he : r ≠ a ∧ r ≠ b := by
    unfold k at hne
    unfold r
    split_ifs at * <;> omega
  exact ⟨r,hr,he.1,he.2,ht r (Or.inr rfl)⟩

end Path
end Weyl.Jet.Infinite
