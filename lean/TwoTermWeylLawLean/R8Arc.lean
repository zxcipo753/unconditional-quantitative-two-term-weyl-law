module
public import TwoTermWeylLawLean.R8Reversal

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

def runLength (i k : ℕ) := ∑ r ∈ Finset.Ico i k, p.l r

theorem run_derivative {i k : ℕ} (hi : i ∈ Icc 1 q) (hk : k ∈ Icc 1 q) (h : i ≤ k)
    (a : Fin (2*(d-1))) :
    D a (p.runLength i k) = p.form k a - p.form i a := by
  rw [runLength,map_sum,← Finset.sum_Ico_sub (fun r => p.form r a) h]
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hr
  have hq := hb.trans_le hk.2
  simpa only [ite_eq_right hq.ne] using
    (p.one_step (i:=r) ⟨hi.1.trans ha,hq.le⟩ a).symm

theorem arc_drift {i k : ℕ} (hi : i ∈ Icc 1 q) (hk : k ∈ Icc 1 q) (h : i ≤ k)
    (x) (hp : p.posMap j i x = 0)
    (hb : ∀ r ∈ Icc 1 q, r ≠ k → ∀ y, p.bend j r x y = 0)
    (hs : ∀ r ≤ q, p.speedSq j x r = p.speedSq j x 0) :
    p.inclination j x k = j (p.runLength i k) * p.speedSq j x k := by
  have he (r) (hr : r ∈ Finset.Ico i k) :
      p.inclination j x (r+1) - p.inclination j x r =
        j (p.l r)*p.speedSq j x k := by
    obtain ⟨ha,hc⟩ := Finset.mem_Ico.mp hr
    have ht := hc.trans_le hk.2
    have hm : r ∈ Icc 1 q := ⟨hi.1.trans ha,ht.le⟩
    have hv := p.inclination_step j x hm
    rw [succQ,ite_eq_right ht.ne,hb r hm hc.ne x,add_zero,hs r ht.le,← hs k hk.2] at hv
    rw [hv,add_sub_cancel_left]
  have hv := Finset.sum_congr rfl he
  rw [Finset.sum_Ico_sub _ h,← Finset.sum_mul,← map_sum] at hv
  rw [show p.inclination j x i = 0 by rw [inclination,hp,dotProduct_zero],sub_zero] at hv
  exact hv

end Path
end Weyl.Jet.Infinite
