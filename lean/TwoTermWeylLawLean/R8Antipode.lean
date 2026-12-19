module
public import TwoTermWeylLawLean.R8NoTwo

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

def exceptional (i k : ℕ) :=
  ∃ x, x ≠ 0 ∧ p.posMap j i x = 0 ∧
    ∀ r ∈ Icc 1 q, r ≠ i → r ≠ k → ∀ y, p.bend j r x y = 0

theorem exception_length (hj : Function.Injective j) (hr : Anisotropic F)
    (hd : 1 ≤ d) {i k : ℕ} (hi : i ∈ Icc 1 q) (hk : k ∈ Icc 1 q) (h : i ≤ k)
    (ht : p.exceptional j i k) : 2 * p.runLength i k = p.action := by
  obtain ⟨x,hn,hp,ht⟩ := ht
  have hb (r) (h₁ : r ∈ Icc 1 q) (h₂ : r ≠ k) (y) : p.bend j r x y = 0 := by
    by_cases he : r=i
    · subst r
      rw [p.bend_symm j hi,bend,hp,dotProduct_zero]
    exact ht r h₁ he h₂ y
  have he := cyclic_constant hk (p.speedSq j x) (by simp [speedSq,velMap,p.close])
    (fun r h h' => p.conserve_speed j hj hd h x (hb r h h'))
  have hs : p.speedSq j x k ≠ 0 := by
    rw [he _ hk.2,← he _ hi.2]
    exact fun hz => hn (p.phase_rank hd j hj hi x hp (hr _ _ hz))
  have hh := p.reversal j hj hd hk x hb hs
  rw [p.arc_drift j hi hk h x hp hb he,← mul_assoc] at hh
  apply hj
  rw [map_mul,map_ofNat]
  exact mul_right_cancel₀ hs hh

theorem arc_strict {i k l : ℕ} (hi : i ∈ Icc 1 q) (hk : i ≤ k) (hl : k < l)
    (hq : l ≤ q) : e (p.runLength i k) < e (p.runLength i l) := by
  have hp : 0 < ∑ r ∈ Finset.Ico k l, e (p.l r) :=
    Finset.sum_pos (fun r h =>
      p.length_pos r ⟨hi.1.trans (hk.trans (Finset.mem_Ico.mp h).1),
        (Finset.mem_Ico.mp h).2.le.trans hq⟩)
      ⟨k,Finset.mem_Ico.mpr ⟨le_rfl,hl⟩⟩
  rw [runLength,runLength,map_sum,map_sum,← Finset.sum_Ico_consecutive _ hk hl.le]
  exact lt_add_of_pos_right _ hp

end Path
end Weyl.Jet.Infinite
