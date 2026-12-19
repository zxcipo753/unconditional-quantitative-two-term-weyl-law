module

public import TwoTermWeylLawLean.JetRadicalSum
public import TwoTermWeylLawLean.JetPathAction

@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Weyl.Jet.Infinite

variable {d q : ℕ} {A K E : Type} [CommRing A] [Algebra ℚ A] [_root_.Field K]
    [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path

variable (p : Path d q D e) [_root_.Field E] [CharZero E] (j : A →+* E)
    (hj : Function.Injective j) (F : Subfield E)
    (ha : j p.action ∈ F) (hp : ∀ i ∈ Icc 1 q, ∀ b, j (p.P i b) ∈ F)

include hj ha hp in
theorem lengths_in_field (i : ℕ) (hi : i ∈ Icc 1 q) : j (p.l i) ∈ F := by
  let x := fun i : Fin q => j (p.l (i.val+1))
  have hs : ∑ i, x i ∈ F := by
    rw [action,map_sum,← Fin.sum_univ_eq_sum_range] at ha
    exact ha
  have hsq (t : Fin q) : x t ^ 2 ∈ F := by
    have ht : t.val+1 ∈ Icc 1 q := ⟨Nat.succ_pos _,t.isLt⟩
    unfold x
    rw [← map_pow,p.square _ ht,map_sum]
    apply F.sum_mem
    intro b _
    rw [map_pow,map_sub]
    exact F.pow_mem (F.sub_mem (hp _ (cyclic_mem ht) b) (hp _ ht b)) _
  have hn (I : Finset (Fin q)) (hI : I.Nonempty) : ∑ t ∈ I, x t ≠ 0 := by
    unfold x
    rw [← map_sum]
    exact fun he => p.no_zero_sum _ hI (hj (he.trans (map_zero j).symm))
  have h := radicals_in_base F x hs hsq hn (⟨i-1,by have := hi.1; have := hi.2; omega⟩ : Fin q)
  simpa only [x,Nat.sub_add_cancel hi.1] using h

include hj ha hp in
theorem orientation (hq : 1 ≤ q) (i : ℕ) (hi : i ≤ q) (b : Fin d) : j (p.u i b) ∈ F := by
  have h (a : ℕ) (ha' : a ∈ Icc 1 q) : j (p.u a b) ∈ F := by
    have hn : j (p.l a) ≠ 0 := by
      intro he
      have hz := hj (he.trans (map_zero j).symm)
      have hh := p.length_pos a ha'
      rw [hz,map_zero] at hh
      exact lt_irrefl _ hh
    have hl := p.lengths_in_field j hj F ha hp a ha'
    have hd := F.sub_mem (hp _ (cyclic_mem ha') b) (hp _ ha' b)
    rw [← map_sub,p.edge _ ha',map_mul] at hd
    simpa only [mul_div_cancel_left₀ _ hn] using F.div_mem hd hl
  rcases Nat.eq_zero_or_pos i with rfl|hpos
  · rw [← p.close]; exact h q ⟨hq,le_rfl⟩
  exact h i ⟨hpos,hi⟩

end Path

end Weyl.Jet.Infinite
