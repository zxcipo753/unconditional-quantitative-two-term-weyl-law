module
public import TwoTermWeylLawLean.R9Ivrii.SheetQuotient

/-! # Detecting transpositions by products with their conjugates -/
public section
noncomputable section
namespace Ivrii.Formal
open Equiv Equiv.Perm
variable {m : ℕ} {α : Type} [DecidableEq α]

def ShortProducts (t : Perm α) : Prop :=
  ∀ p : Perm α, (t * (p * t * p⁻¹)) ^ 2 = 1 ∨ (t * (p * t * p⁻¹)) ^ 3 = 1

theorem swap_short (a b : α) : ShortProducts (swap a b) := by
  intro p
  rw [← swap_apply_apply]
  by_cases hab : a = b
  · subst b; rw [swap_eq_one_iff.mpr rfl,swap_eq_one_iff.mpr rfl]; simp
  have hcd := p.injective.ne hab
  generalize p a = c at *
  generalize p b = d at *
  by_cases h : swap a b c = c ∧ swap a b d = d
  · left
    rw [sq,← mul_assoc,mul_swap_eq_swap_mul (swap a b),h.1,h.2,mul_swap_mul_self,swap_mul_self]
  have tri (i j k : α) (h1 : i ≠ j) (h2 : i ≠ k) : (swap i j * swap i k) ^ 3 = 1 := by
    have braid (x y : α) (hy : i ≠ y) (he : x ≠ y) :
        swap i x * swap i y * swap i x = swap x y := by
      rw [mul_swap_eq_swap_mul (swap i x),swap_apply_left,swap_apply_of_ne_of_ne hy.symm he.symm,
        mul_swap_mul_self]
    by_cases h3 : j = k
    · subst k; rw [swap_mul_self,one_pow]
    rw [pow_succ,sq,← mul_assoc (swap i j * swap i k) (swap i j) (swap i k),braid j k h2 h3,
      mul_assoc,← mul_assoc (swap i k),braid k j h1 (Ne.symm h3),swap_comm k j,swap_mul_self]
  right
  have hs : c = a ∨ c = b ∨ d = a ∨ d = b := by
    by_contra! he
    exact h ⟨swap_apply_of_ne_of_ne he.1 he.2.1,swap_apply_of_ne_of_ne he.2.2.1 he.2.2.2⟩
  rcases hs with hc|hc|hd|hd
  · subst c; apply tri <;> grind
  · subst c; rw [swap_comm a b]; apply tri <;> grind
  · subst d; rw [swap_comm c a]; apply tri <;> grind
  · subst d; rw [swap_comm a b,swap_comm c b]; apply tri <;> grind

end Ivrii.Formal
