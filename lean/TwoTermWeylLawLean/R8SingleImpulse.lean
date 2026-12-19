module
public import TwoTermWeylLawLean.R8Cycle

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

/-- The only nonzero change in the inclination has to reverse the
incident inclination and to absorb the drift over the entire cycle. -/
theorem impulse {k : ℕ} (hk : k ∈ Icc 1 q) (L Q W B : ℕ → F) (H : F)
    (hb : ∀ i ∈ Icc 1 q, i ≠ k → B i = 0)
    (ha : ∀ i ∈ Icc 1 q, Q (succQ q i) = Q i + B i + L i * H)
    (hw : ∀ i ∈ Icc 1 q, W (succQ q i) - W i = 2*L i*(Q i+B i)+L i^2*H) :
    B k + (∑ a ∈ Finset.range q, L (a+1))*H = 0 ∧ B k * (2*Q k + B k) = 0 := by
  have hq := hk.1.trans hk.2
  constructor
  · rw [← isolated hk B hb,Finset.sum_mul,← Finset.sum_add_distrib,← cycle_sum hq Q]
    refine Finset.sum_congr rfl fun a h => ?_
    rw [ha _ ⟨Nat.succ_pos _,Finset.mem_range.mp h⟩]
    ring
  let g i := B i * (2*Q i + B i)
  have hg (i) (hi : i ∈ Icc 1 q) (he : i ≠ k) : g i = 0 := by simp [g,hb i hi he]
  change g k = 0
  rw [← isolated hk g hg,← cycle_sum hq (fun a => Q a ^ 2 - H*W a)]
  refine Finset.sum_congr rfl fun a h => ?_
  have hi : a+1 ∈ Icc 1 q := ⟨Nat.succ_pos _,Finset.mem_range.mp h⟩
  unfold g
  rw [ha _ hi,sub_eq_iff_eq_add.mp (hw _ hi)]
  ring

end Weyl.Jet.Infinite
