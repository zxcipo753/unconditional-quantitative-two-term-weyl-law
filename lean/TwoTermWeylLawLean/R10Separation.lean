module
public import TwoTermWeylLawLean.R10Gradient

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


theorem separate {r t m b : ℝ} (hr : 0 ≤ r) (ht : 1 ≤ t)
    (hb : 0 ≤ b) (hm : b^2 = m+1)
    (he : (m ≤ t^2 ∧ t ≤ r) ∨ (t^2 ≤ m ∧ r ≤ t)) :
    |r-t| * b ≤ 2*|m-r^2| := by
  rcases he with ⟨hx,hy⟩|⟨hx,hy⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    have hh : b ≤ t+1 := by nlinarith
    nlinarith [neg_le_abs (m-r^2),mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ t+1-b by linarith)]
  rw [abs_of_nonpos (sub_nonpos.mpr hy),neg_sub]
  have ht' : t ≤ b := by nlinarith
  rcases le_or_gt b (t+1) with hl|hl
  · nlinarith [le_abs_self (m-r^2),mul_nonneg (sub_nonneg.mpr hy)
      (show 0 ≤ 2*t-b by linarith),mul_nonneg hr (sub_nonneg.mpr hy)]
  have h' : (t-r)*(b-t) ≤ m-t^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ b-t by linarith) hb,mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ b-1 by linarith),
      mul_nonneg hr (sub_nonneg.mpr ht'),sq_nonneg (b-t)]
  nlinarith [le_abs_self (m-r^2),mul_nonneg hr (sub_nonneg.mpr hy)]

theorem vector_gap {g a b r s x y z : ℝ}
    (hg : 0 ≤ g) (hb : 0 < b) (hr : 0 ≤ r) (hs : 0 < s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h₁ : g*b ≤ 2*a) (h₂ : g*r ≤ a) (he : a*z ≤ x + r*y)
    (h : s = b+r) :
    (g*z)^2 ≤ 18*((x/b)^2 + y^2) := by
  have hh : g*z ≤ 3*(x/b+y) := by
    apply le_of_mul_le_mul_left _ hs
    have ht : x ≤ s*(x/b) := by
      rw [h,mul_div_assoc',le_div_iff₀ hb]
      nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right (show s*g ≤ 3*a by rw [h]; linarith) hz,
      he,ht,mul_le_mul_of_nonneg_right (show r ≤ s by linarith) hy]
  nlinarith [sq_nonneg (x/b-y),mul_nonneg hg hz,div_nonneg hx hb.le]


end Weyl.Fringe
