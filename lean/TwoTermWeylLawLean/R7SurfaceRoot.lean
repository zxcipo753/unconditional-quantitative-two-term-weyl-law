module
public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

def centre (α : ℝ) := 4*α-1-3*α^2
def spread (α : ℝ) := 2*(1-α)*Real.sqrt (2*α^2-2*α+1)
def surface (α : ℝ) := centre α + spread α

def secular (α y : ℝ) :=
  y^2 - 2 * centre α * y + (1-α)^3 * ((1-α)-4)

theorem radicand (α : ℝ) : 0 < 2*α^2-2*α+1 := by
  nlinarith [sq_nonneg (α-1/2)]

theorem split_secular (α y : ℝ) :
    secular α y = (y-surface α)*(y+spread α-centre α) := by
  have he : spread α ^ 2 = (2*(1-α))^2 * (2*α^2-2*α+1) := by
    rw [spread,mul_pow,Real.sq_sqrt (radicand α).le]
  unfold secular surface centre
  linear_combination he

variable {α : ℝ}

theorem surface_pos (hl : -1 < α) (hu : α < 1) :
    0 < surface α ∧ centre α < spread α := by
  have h₁ : 0 < spread α := mul_pos (by linarith) (Real.sqrt_pos.mpr (radicand α))
  have hh : secular α 0 < 0 := by
    rw [secular,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,zero_add]
    exact mul_neg_of_pos_of_neg (pow_pos (by linarith) 3) (by linarith)
  rw [split_secular,zero_sub,zero_add,neg_mul,neg_lt_zero] at hh
  rcases (mul_pos_iff.mp hh) with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨ha,sub_pos.mp hb⟩
  unfold surface at ha
  linarith

theorem surface_le (hl : -1 < α) (hu : α < 1) :
    surface α ≤ 1 ∧ (surface α = 1 ↔ α = 0) := by
  have he : secular α 1 = α^4 := by unfold secular centre; ring
  rw [split_secular] at he
  have hp : 0 < 1+spread α-centre α := by linarith [(surface_pos hl hu).2]
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by rw [he]; positivity : 0 ≤ (1-surface α)*(1+spread α-centre α)) hp)
  constructor
  · intro h
    rw [h,sub_self,zero_mul] at he
    exact by_contra fun hn => pow_ne_zero 4 hn he.symm
  intro h
  subst α
  norm_num [surface,centre,spread]

theorem secular_unique (hl : -1 < α) (hu : α < 1) {y : ℝ} (hy : 0 ≤ y) :
    secular α y = 0 ↔ y = surface α := by
  have hp : 0 < y+spread α-centre α := by linarith [(surface_pos hl hu).2]
  rw [split_secular,mul_eq_zero,or_iff_left hp.ne',sub_eq_zero]

end Weyl.HalfSpace
