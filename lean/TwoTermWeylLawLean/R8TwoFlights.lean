module
public import TwoTermWeylLawLean.R8ParallelFlat

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

theorem both_incident [IsDomain A] [CharZero A] (hj : Function.Injective j)
    (hd : 1 ≤ d) {i : ℕ} (hi : i ∈ Icc 1 q) (h : p.live i) :
    let k := if i=1 then q else i-1
    ∀ r, r=i ∨ r=k → Transcendental (p.angular j r) (p.l r) := by
  intro k r hr
  have hi₁ := hi.1
  have hi₂ := hi.2
  have hn : p.l r ∉ p.angular j r := by
    intro hl
    rcases hr with rfl|rfl
    · exact (p.angular_flat j hj hd hi hl).1 h
    have hk : k ∈ Icc 1 q := by unfold k; split <;> constructor <;> omega
    have he : (if k=q then 1 else k+1) = i := by
      unfold k
      split_ifs <;> omega
    exact (p.angular_flat j hj hd hk hl).2 (he.symm ▸ h)
  obtain ⟨x,hx,hr'⟩ := not_forall.mp hn |>.imp fun _ h' => not_imp.mp h'
  exact transcendence j hj (rate (D:=D) j x) (rate_add j x) (rate_mul j x)
    (p.angular j r) (fun _ h' => h' x hx) hr'

end Path
end Weyl.Jet.Infinite
