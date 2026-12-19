module
public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

/-- Cancellation of normal jets through order |S| by adding the
exponentials with exponents -ρ j to the two travelling waves. -/
def Jets (S : Finset ℕ) (ρ : ℕ → ℂ) (x y A B : ℂ) :=
  ∃ c : ℕ → ℂ, ∀ n ≤ S.card,
    A*x^n + B*y^n + ∑ j ∈ S, c j * (-ρ j)^n = 0

theorem strip_root {S : Finset ℕ} {r : ℕ} (hr : r ∉ S)
    {ρ : ℕ → ℂ} {x y A B : ℂ} (h : Jets (insert r S) ρ x y A B) :
    Jets S ρ x y (A*(x+ρ r)) (B*(y+ρ r)) := by
  obtain ⟨c,hc⟩ := h
  rw [Finset.card_insert_of_notMem hr] at hc
  refine ⟨fun j => c j * (ρ r - ρ j),fun n hn => ?_⟩
  have h₁ := hc n (by omega)
  have h₂ := hc (n+1) (by omega)
  rw [Finset.sum_insert hr] at h₁ h₂
  have he : ∑ j ∈ S, c j * (ρ r - ρ j) * (-ρ j)^n =
      (∑ j ∈ S, c j * (-ρ j)^(n+1)) + ρ r * ∑ j ∈ S, c j * (-ρ j)^n := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  linear_combination h₂ + ρ r * h₁

theorem restore_root {S : Finset ℕ} {r : ℕ} (hr : r ∉ S)
    {ρ : ℕ → ℂ} {x y A B : ℂ} (hd : ∀ j ∈ S, ρ r ≠ ρ j)
    (h : Jets S ρ x y (A*(x+ρ r)) (B*(y+ρ r))) :
    Jets (insert r S) ρ x y A B := by
  obtain ⟨c,hc⟩ := h
  let b := fun j => c j / (ρ r - ρ j)
  let a := -(A+B+∑ j ∈ S, b j)
  refine ⟨fun j => if j=r then a else b j,?_⟩
  rw [Finset.card_insert_of_notMem hr]
  intro n hn
  have he : ∑ j ∈ insert r S, (if j=r then a else b j) * (-ρ j)^n =
      a * (-ρ r)^n + ∑ j ∈ S, b j * (-ρ j)^n := by
    rw [Finset.sum_insert hr,ite_eq_left rfl]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [ite_eq_right (show j ≠ r from fun he => hr (he ▸ hj))]
  rw [he]
  clear he
  induction n with
  | zero => simp only [pow_zero,mul_one,a]; ring
  | succ n ih =>
    have hh : ∑ j ∈ S, c j * (-ρ j)^n =
        (∑ j ∈ S, b j * (-ρ j)^(n+1)) + ρ r * ∑ j ∈ S, b j * (-ρ j)^n := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      unfold b
      have hne := sub_ne_zero.mpr (hd j hj)
      field_simp
      ring
    have hx := hc n (by omega)
    rw [hh] at hx
    linear_combination hx - ρ r * ih (by omega)

theorem jets_iff (S : Finset ℕ) (ρ : ℕ → ℂ) (x y A B : ℂ) (hi : Set.InjOn ρ S) :
    Jets S ρ x y A B ↔ A*(∏ j ∈ S, (x+ρ j)) + B*(∏ j ∈ S, (y+ρ j)) = 0 := by
  induction S using Finset.induction_on generalizing A B with
  | empty => simp [Jets]
  | @insert r S hr ih =>
    rw [Finset.prod_insert hr,Finset.prod_insert hr,← mul_assoc,← mul_assoc,
      ← ih _ _ (hi.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)))]
    exact ⟨strip_root hr,restore_root hr fun j hj he =>
      hr ((hi (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) he).symm ▸ hj)⟩

end Weyl.HalfSpace
