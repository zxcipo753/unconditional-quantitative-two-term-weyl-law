module
public import TwoTermWeylLawLean.R9Ivrii.TaylorSeries
public import Mathlib.Data.Finsupp.Weight

/-! ## Equality of series through a given total degree -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii

variable {σ : Type} {a b c d : MvPowerSeries σ ℝ} {k : ℕ}

def AgreeThrough (k : ℕ) (a b : MvPowerSeries σ ℝ) : Prop :=
  ∀ i : σ →₀ ℕ, i.degree ≤ k → coeff i a = coeff i b

theorem AgreeThrough.refl (a : MvPowerSeries σ ℝ) (k : ℕ) : AgreeThrough k a a :=
  fun _ _ => rfl

theorem AgreeThrough.center (h : constantCoeff a = constantCoeff b) :
    AgreeThrough 0 a b := by
  intro i hi
  rw [(Finsupp.degree_eq_zero_iff i).mp (Nat.eq_zero_of_le_zero hi), coeff_zero_eq_constantCoeff, h]

theorem AgreeThrough.succ (h : constantCoeff a = constantCoeff b)
    (hp : ∀ i, AgreeThrough k (pderiv i a) (pderiv i b)) : AgreeThrough (k+1) a b := by
  intro d hd
  by_cases he : d = 0
  · rw [he,coeff_zero_eq_constantCoeff,h]
  obtain ⟨i,hi : d i ≠ 0⟩ := Finsupp.ne_iff.mp he
  have hle : Finsupp.single i 1 ≤ d := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using Nat.one_le_iff_ne_zero.mpr hi
    · simp [Finsupp.single_eq_of_ne hj]
  let e := d - Finsupp.single i 1
  have he' : e + Finsupp.single i 1 = d := tsub_add_cancel_of_le hle
  have hk : e.degree ≤ k := by
    rw [← he',map_add,Finsupp.degree_single] at hd
    exact Nat.le_of_succ_le_succ hd
  have hh := hp i e hk
  rw [coeff_pderiv,coeff_pderiv,he'] at hh
  exact mul_right_cancel₀ (show (e i : ℝ) + 1 ≠ 0 by positivity) hh

theorem AgreeThrough.add (h : AgreeThrough k a b) (h' : AgreeThrough k c d) :
    AgreeThrough k (a+c) (b+d) := by
  intro i hi
  rw [map_add,map_add,h i hi,h' i hi]

theorem AgreeThrough.mul (h : AgreeThrough k a b) (h' : AgreeThrough k c d) :
    AgreeThrough k (a*c) (b*d) := by
  classical
  intro i hi
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have he := Finset.mem_antidiagonal.mp hp
  rw [← he,map_add] at hi
  rw [h _ ((Nat.le_add_right _ _).trans hi),h' _ ((Nat.le_add_left _ _).trans hi)]

theorem AgreeThrough.sum {ι : Type} (s : Finset ι) {f g : ι → MvPowerSeries σ ℝ}
    (h : ∀ i ∈ s, AgreeThrough k (f i) (g i)) :
    AgreeThrough k (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro j hj
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi j hj

theorem eq_of_agreeThrough (h : ∀ k : ℕ, AgreeThrough k a b) : a = b := by
  ext d
  exact h d.degree d le_rfl

end Ivrii
