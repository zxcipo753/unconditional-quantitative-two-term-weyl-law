module
public import TwoTermWeylLawLean.R8Jacobi
public import TwoTermWeylLawLean.R8CenterBlind

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

/-- Even after pinning any one mirror and prescribing fewer than d−1
additional linear measurements, another contact focuses a free variation. -/
theorem focus {k : ℕ} (hk : k ∈ Icc 1 q)
    (L : Coord (2*(d-1)) K →ₗ[K] Coord m K) (hm : m < d-1) :
    ∃ x, p.posMap e k x = 0 ∧ L x = 0 ∧ ∃ i ∈ Icc 1 q, i ≠ k ∧ p.bend e i x x < 0 := by
  obtain ⟨x,hx,hz,hl⟩ := p.center_blind hk L hm
  have hk₁ := hk.1
  have hk₂ := hk.2
  have hp : 0 < ∑ a ∈ Finset.range q, p.kinetic x (a+1) := by
    refine Finset.sum_pos' (fun a ha => p.kin_nonneg x
      ⟨Nat.succ_pos _,Finset.mem_range.mp ha⟩)
      ⟨k-1,Finset.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hk₁]
    exact p.kin_strict (by omega) hk hx hz
  rw [p.balance (hk₁.trans hk₂) x,neg_pos] at hp
  refine ⟨x,hz,hl,?_⟩
  by_contra! hn
  refine hp.not_ge (Finset.sum_nonneg fun a ha => ?_)
  by_cases he : a+1=k
  · rw [he,bend,hz,dotProduct_zero]
  exact hn (a+1) ⟨Nat.succ_pos _,Finset.mem_range.mp ha⟩ he

theorem live_away (hd : 2 ≤ d) {k : ℕ} (hk : k ∈ Icc 1 q) :
    ∃ i ∈ Icc 1 q, i ≠ k ∧ p.live i := by
  obtain ⟨x,_,_,i,hi,hne,h⟩ := p.focus hk (m:=0) 0 (by omega)
  exact ⟨i,hi,hne,x,x,h.ne⟩

end Path
end Weyl.Jet.Infinite
