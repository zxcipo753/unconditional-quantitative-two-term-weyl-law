module
public import TwoTermWeylLawLean.R7AffineMotion

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [IsDomain A] [Algebra A F] [IsFractionRing A F]

/-- Extend a directional derivative with values in the fraction field
by the quotient rule, including its value on the original ring. -/
theorem fraction_rate (D : A → F) (ha : ∀ a b, D (a+b) = D a + D b)
    (hm : ∀ a b, D (a*b) = algebraMap A F a * D b + algebraMap A F b * D a) :
    ∃ r : F → F, (∀ a, r (algebraMap A F a) = D a) ∧
      (∀ a b, r (a+b) = r a + r b) ∧ (∀ a b, r (a*b) = a * r b + b * r a) := by
  let j := algebraMap A F
  have hj : Function.Injective j := IsFractionRing.injective A F
  have repr (z : F) : ∃ a b : A, j b ≠ 0 ∧ j a = z * j b := by
    obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective A z
    have hn : j b ≠ 0 := fun he => nonZeroDivisors.ne_zero hb (hj (he.trans (map_zero j).symm))
    exact ⟨a,b,hn,(div_eq_iff hn).mp h⟩
  choose n d hd he using repr
  let r := fun z => (D (n z) - z * D (d z)) / j (d z)
  have spec (z : F) (a b : A) (hb : j b ≠ 0) (hz : j a = z * j b) :
      r z * j b + z * D b = D a := by
    have hh : n z * b = a * d z := hj (by rw [map_mul,map_mul,he,hz,mul_assoc,mul_assoc,mul_comm (j b)])
    have hu := congrArg D hh
    rw [hm,hm,he,hz] at hu
    apply mul_left_cancel₀ (hd z)
    rw [mul_add,← mul_assoc,show j (d z) * r z = D (n z) - z * D (d z) from
      mul_div_cancel₀ _ (hd z)]
    linear_combination hu
  refine ⟨r,?_,?_,?_⟩
  · have h := hm 1 1
    simp only [one_mul,map_one] at h
    intro a
    simpa only [map_one,mul_one,show D 1 = 0 by linear_combination -h,mul_zero,add_zero] using
      spec (j a) a 1 (by simp) (by simp)
  · intro x y
    have hh := spec (x+y) (n x * d y + n y * d x) (d x * d y)
      (by rw [map_mul]; exact mul_ne_zero (hd x) (hd y)) (by simp only [map_mul,map_add,he]; ring)
    rw [ha,hm,hm,hm,map_mul,he,he] at hh
    apply mul_right_cancel₀ (mul_ne_zero (hd x) (hd y))
    linear_combination hh - j (d y) * spec x _ _ (hd x) (he x) - j (d x) * spec y _ _ (hd y) (he y)
  intro x y
  have hh := spec (x*y) (n x * n y) (d x * d y) (by rw [map_mul]; exact mul_ne_zero (hd x) (hd y))
    (by simp only [map_mul,he]; ring)
  rw [hm,hm,map_mul,he,he] at hh
  apply mul_right_cancel₀ (mul_ne_zero (hd x) (hd y))
  linear_combination hh - y * j (d y) * spec x _ _ (hd x) (he x) -
    x * j (d x) * spec y _ _ (hd y) (he y)

end Weyl.Jet.Infinite
