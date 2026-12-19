module
public import TwoTermWeylLawLean.R7Transport

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)

def arc (n : ℕ) := ∑ i ∈ Finset.range n, p.l (i+1)

theorem unroll {n : ℕ} (hn : n ≤ q) :
    p.spin n *ᵥ p.P 1 + p.offset n =
      p.weight n • (p.P (if n=q then 1 else n+1) - p.arc n • p.u n) := by
  induction n with
  | zero => simp [spin,offset,weight,arc]
  | succ n ih =>
    have h := ih (by omega)
    rw [ite_eq_right (show n ≠ q by omega)] at h
    have he : p.P (if n+1=q then 1 else n+1+1) - p.P (n+1) = p.l (n+1) • p.u (n+1) :=
      funext (p.edge _ ⟨Nat.succ_pos _,hn⟩)
    have ha : p.arc (n+1) = p.arc n + p.l (n+1) := Finset.sum_range_succ _ _
    rw [spin,offset,← mulVec_mulVec,← add_assoc,← mulVec_add,← add_sub_assoc,h,
      smul_sub,sub_right_comm,sub_self,zero_sub,mulVec_neg,mulVec_smul,mulVec_smul,
      p.step_spin hn,weight,sub_eq_iff_eq_add.mp he,ha]
    module

/-- The linear product fixes the incoming direction. The affine product
moves the initial point by minus the perimeter along that direction. -/
theorem loop_eq :
    p.spin q *ᵥ p.u 0 = p.weight q • p.u 0 ∧
    p.spin q *ᵥ p.P 1 + p.offset q =
      p.weight q • (p.P 1 - p.action • p.u 0) := by
  have hv := p.spin_direction (le_refl q)
  have hx := p.unroll (le_refl q)
  rw [p.close] at hv
  rw [ite_eq_left rfl,p.close] at hx
  exact ⟨hv,hx⟩

end Path
end Weyl.Jet.Infinite
