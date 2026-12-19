module
public import TwoTermWeylLawLean.R8Curvature

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

def succQ (q i : ℕ) := if i=q then 1 else i+1

theorem cycle_sum (hq : 1 ≤ q) (f : ℕ → F) :
    ∑ a ∈ Finset.range q, (f (succQ q (a+1)) - f (a+1)) = 0 := by
  let g a := f (succQ q a)
  have he (a) (ha : a ∈ Finset.range q) :
      f (succQ q (a+1)) - f (a+1) = g (a+1) - g a := by
    simp [g,succQ,(Finset.mem_range.mp ha).ne]
  rw [Finset.sum_congr rfl he,Finset.sum_range_sub]
  simp [g,succQ,show 0 ≠ q by omega]

theorem isolated {k : ℕ} (hk : k ∈ Icc 1 q) (f : ℕ → F)
    (h : ∀ i ∈ Icc 1 q, i ≠ k → f i = 0) :
    ∑ a ∈ Finset.range q, f (a+1) = f k := by
  have h₁ := hk.1
  have h₂ := hk.2
  rw [Finset.sum_eq_single_of_mem (k-1) (Finset.mem_range.mpr (by omega)),
    Nat.sub_add_cancel h₁]
  exact fun a ha he => h _ ⟨Nat.succ_pos _,Finset.mem_range.mp ha⟩ (by omega)

theorem cyclic_constant {k : ℕ} (hk : k ∈ Icc 1 q) (f : ℕ → F) (hf : f q = f 0)
    (h : ∀ i ∈ Icc 1 q, i ≠ k → f i = f (i-1)) :
    ∀ i ≤ q, f i = f 0 := by
  have he := isolated hk (fun i => f i - f (i-1))
    (fun i hi hn => sub_eq_zero.mpr (h i hi hn))
  simp only [Nat.add_sub_cancel,Finset.sum_range_sub,hf,sub_self] at he
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    apply Eq.trans _ (ih (by omega))
    by_cases hn : i+1=k
    · subst k
      exact sub_eq_zero.mp he.symm
    exact h _ ⟨Nat.succ_pos _,hi⟩ hn

end Weyl.Jet.Infinite
