module
public import TwoTermWeylLawLean.R8Arc
public import TwoTermWeylLawLean.R8ImpulseRank

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

theorem no_ordered_pair [CharZero A] [IsDomain A] (hj : Function.Injective j)
    (hr : Anisotropic F) (hd : 2 ≤ d) {i k : ℕ}
    (hi : i ∈ Icc 1 q) (hk : k ∈ Icc 1 q) (h : i ≤ k) : ¬p.twoCenters j i k := by
  intro ht
  obtain ⟨x,hp,hx⟩ := p.impulse_free j hj hr hd hi hk ht
  have hn : x ≠ 0 := by intro he; apply hx; rw [he,dotProduct_zero]
  have hb := p.one_impulse j hi ht hp
  have he := cyclic_constant hk (p.speedSq j x) (by simp [speedSq,velMap,p.close])
    (fun r h h' => p.conserve_speed j hj (by omega) h x (hb r h h'))
  have hs : p.speedSq j x k ≠ 0 := by
    rw [he _ hk.2,← he _ hi.2]
    exact fun hz => hn (p.phase_rank (by omega) j hj hi x hp (hr _ _ hz))
  have hh := p.reversal j hj (by omega) hk x hb hs
  rw [p.arc_drift j hi hk h x hp hb he,← mul_assoc] at hh
  have ha : 2*p.runLength i k = p.action := by
    apply hj
    rw [map_mul,map_ofNat]
    exact mul_right_cancel₀ hs hh
  have hf : p.form k = p.form i := by
    ext a
    have hu := congrArg (D a) ha
    rw [two_mul,map_add,p.action_constant (hi.1.trans hi.2),← two_mul,
      p.run_derivative hi hk h] at hu
    exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left (by norm_num))
  exact hx (by rw [hf]; exact p.momentum_fix j _ hp)

theorem no_two_centers [CharZero A] [IsDomain A] (hj : Function.Injective j)
    (hr : Anisotropic F) (hd : 2 ≤ d) {i k : ℕ}
    (hi : i ∈ Icc 1 q) (hk : k ∈ Icc 1 q) : ¬p.twoCenters j i k := by
  rcases le_total i k with h|h
  · exact p.no_ordered_pair j hj hr hd hi hk h
  exact fun ht => p.no_ordered_pair j hj hr hd hk hi h
    (fun r h₀ h₁ h₂ => ht r h₀ h₂ h₁)

end Path
end Weyl.Jet.Infinite
