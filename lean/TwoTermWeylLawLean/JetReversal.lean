module

public import TwoTermWeylLawLean.JetCalculus

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

/-- Positivity and the two unit equations fix the sign in a closed
two-edge polygon. -/
theorem opposite {u v : V d} {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (hc : l • u + m • v = 0) :
    l = m ∧ u = -v := by
  have he := eq_neg_of_add_eq_zero_left hc
  have hsq := congrArg (fun w => ⟪w,w⟫) he
  simp only [inner_neg_left,inner_neg_right,neg_neg,real_inner_smul_right,
    real_inner_smul_left,hu,hv,mul_one] at hsq
  have hh : l = m := by nlinarith
  rw [hh,← smul_neg] at he
  exact ⟨hh,smul_right_injective _ hm.ne' he⟩

theorem opposite_linear {u v : V d} {l p q : ℝ} (hl : 0 < l)
    (hu : ⟪u,u⟫ = 1) {x y : V d} (hx : ⟪x,u⟫ = 0) (hy : ⟪y,v⟫ = 0) (hv : v = -u)
    (hc : l • x + p • u + (l • y + q • v) = 0) : x = -y := by
  rw [hv,inner_neg_right,neg_eq_zero] at hy
  rw [hv,smul_neg] at hc
  have hh := congrArg (fun w => ⟪w,u⟫) hc
  simp only [inner_add_left,inner_neg_left,real_inner_smul_left,hx,hy,hu,inner_zero_left] at hh
  have hp : p = q := by linarith
  apply smul_right_injective _ hl.ne'
  change l • x = l • (-y)
  rw [smul_neg,← add_eq_zero_iff_eq_neg]
  rw [hp] at hc
  calc
    _ = l • x + q • u + (l • y + -(q • u)) := by abel
    _ = _ := hc

variable {U V' P Q : V k → V d} {l m : V k → ℝ}

theorem reversal_derivative (hj : 1 ≤ j)
    (hu : ContDiff ℝ ∞ U) (hv : ContDiff ℝ ∞ V') (hp : ContDiff ℝ ∞ P)
    (hq : ContDiff ℝ ∞ Q) (hl : ContDiff ℝ ∞ l) (hm : ContDiff ℝ ∞ m)
    (hU : same j (fun s => ⟪U s,U s⟫) (fun _ => 1))
    (hV : same j (fun s => ⟪V' s,V' s⟫) (fun _ => 1))
    (hA : same j (fun s => P s - Q s) (fun s => l s • U s))
    (hB : same j (fun s => Q s - P s) (fun s => m s • V' s))
    (hL : 0 < l 0) (hM : 0 < m 0) (x : V k) :
    fderiv ℝ U 0 x = -fderiv ℝ V' 0 x := by
  have hc : l 0 • U 0 + m 0 • V' 0 = 0 := by
    rw [← show P 0 - Q 0 = l 0 • U 0 from hA.1,← show Q 0 - P 0 = m 0 • V' 0 from hB.1]
    abel
  obtain ⟨he,ho⟩ := opposite hL hM hU.1 hV.1 hc
  have h₁ := hA.test hj ((first_test hp x).sub (first_test hq x))
    ((first_test hl x).smul (first_test hu x))
  have h₂ := hB.test hj ((first_test hq x).sub (first_test hp x))
    ((first_test hm x).smul (first_test hv x))
  apply opposite_linear hL hU.1 (unit_tangent hu hU hj x) (unit_tangent hv hV hj x)
    (by rw [ho,neg_neg]) (p := fderiv ℝ l 0 x) (q := fderiv ℝ m 0 x)
  rw [← he] at h₂
  rw [← h₁,← h₂]
  abel

end Jet
end Weyl
