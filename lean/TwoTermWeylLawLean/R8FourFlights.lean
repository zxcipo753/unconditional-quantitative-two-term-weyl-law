module
public import TwoTermWeylLawLean.R8Adjacent
public import TwoTermWeylLawLean.R8Separated
public import TwoTermWeylLawLean.R8ThreeFlights

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

variable [IsDomain A] [CharZero A]

def pairActive (i : ℕ) :=
  ∀ r, r=i ∨ r=predQ q i → Transcendental (p.angular j r) (p.l r)

def fourActive : Prop :=
  ∃ r ∈ Icc 1 q, ∃ s ∈ Icc 1 q, p.pairActive j r ∧ p.pairActive j s ∧ r ≠ s ∧
    predQ q r ≠ s ∧ predQ q s ≠ r

theorem active_at_bend (hj : Function.Injective j) (hd : 1 ≤ d)
    {i : ℕ} (hi : i ∈ Icc 1 q) {x y} (h : p.bend j i x y ≠ 0) :
    p.pairActive j i := by
  intro r hr
  have hi₁ := hi.1
  have hi₂ := hi.2
  have hn : p.l r ∉ p.angular j r := by
    intro hl
    rcases hr with rfl|rfl
    · exact h ((p.angular_flat_field j hj hd hi hl).1 x y)
    have hk : predQ q i ∈ Icc 1 q := by
      unfold predQ; split <;> constructor <;> omega
    have he : (if predQ q i=q then 1 else predQ q i+1) = i := by
      unfold predQ
      split_ifs <;> omega
    have hv := (p.angular_flat_field j hj hd hk hl).2 x y
    rw [he] at hv
    exact h hv
  obtain ⟨z,hz,hz'⟩ := not_forall.mp hn |>.imp fun _ h' => not_imp.mp h'
  exact transcendence j hj (rate (D:=D) j z) (rate_add j z) (rate_mul j z)
    (p.angular j r) (fun _ h' => h' z hz) hz'

/-- Two nonadjacent contacts with both incident lengths transcendental.
For period four this includes every edge of the path. -/
theorem four_flights (hj : Function.Injective j) (hr : Anisotropic F)
    (hd : 2 ≤ d) (hq : 4 ≤ q) : p.fourActive j := by
  apply separated_pair hq (p.pairActive j)
  intro i hi
  obtain ⟨_,_,_,r,hr',h₁,h₂,_,h⟩ := p.adjacent_escape j hj hr hd hi
  exact ⟨r,hr',h₁,h₂,p.active_at_bend j hj (by omega) hr' h⟩

end Path
end Weyl.Jet.Infinite
