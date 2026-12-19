module
public import TwoTermWeylLawLean.R8Leibniz

@[expose] public section
noncomputable section
namespace Weyl.Jet.Infinite
open Finset

variable {A : Type} [CommRing A] [Algebra ℚ A] (δ : Derivation ℚ A A) (I : Ideal A)

def along : Ideal A where
  carrier := {x | ∀ n, iterD δ n x ∈ I}
  zero_mem' n := by rw [map_zero]; exact I.zero_mem
  add_mem' := by
    intro x y hx hy n
    rw [map_add]
    exact I.add_mem (hx n) (hy n)
  smul_mem' := by
    intro a x hx n
    rw [smul_eq_mul,iter_product]
    exact I.sum_mem fun i _ => I.nsmul_mem (I.mul_mem_left _ (hx (n-i))) _

def realIdeal : Prop := ∀ (n : ℕ) (v : Fin n → A), (∑ i, v i * v i) ∈ I → ∀ i, v i ∈ I

theorem leading_square (n : ℕ) (x : A) (h : ∀ i < n, iterD δ i x ∈ I) :
    iterD δ (n+n) (x*x) - (n+n).choose n • (iterD δ n x * iterD δ n x) ∈ I := by
  rw [iter_product]
  have hm : n ∈ range (n+n+1) := mem_range.mpr (by omega)
  rw [← add_sum_erase _ _ hm, Nat.add_sub_cancel_left, add_sub_cancel_left]
  refine I.sum_mem fun i hi => I.nsmul_mem ?_ _
  rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with h' | h'
  · exact I.mul_mem_right _ (h i h')
  have := mem_range.mp (mem_erase.mp hi).2
  exact I.mul_mem_left _ (h _ (by omega))

theorem along_real (hI : realIdeal I) : realIdeal (along δ I) := by
  intro m v hv i n
  revert i
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply hI m (fun j => iterD δ n (v j))
    have hh := hv (n+n)
    rw [map_sum] at hh
    have ht := I.sum_mem (t:=univ) (fun j _ =>
      leading_square δ I n (v j) (fun k hk => ih k hk j))
    rw [sum_sub_distrib,← Finset.smul_sum] at ht
    have hn := I.sub_mem hh ht
    rw [sub_sub_cancel] at hn
    let r : ℚ := (n+n).choose n
    have hr : r ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : n ≤ n+n)).ne'
    have hs := I.mul_mem_left (algebraMap ℚ A r⁻¹) hn
    rw [← Nat.cast_smul_eq_nsmul ℚ,← Algebra.smul_def,inv_smul_smul₀ hr] at hs
    exact hs

end Weyl.Jet.Infinite
