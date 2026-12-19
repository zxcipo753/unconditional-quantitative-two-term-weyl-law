module
public import TwoTermWeylLawLean.R8Bracket

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

theorem compare_margin {w s z t ε : ℝ} (hd : 1 ≤ d) (ht : 0 < t)
    (hs : 0 < s) (he : 0 < ε) (hw : s*t ≤ w) (h : w*z ≤ ε*s*t^d) :
    z ≤ ε*t^(d-1) := by
  apply le_of_mul_le_mul_left _ ((mul_pos hs ht).trans_le hw)
  refine h.trans ?_
  rw [show t^d = t^(d-1)*t by rw [← pow_succ,Nat.sub_add_cancel hd]]
  exact le_trans (le_of_eq (by ring : ε*s*(t^(d-1)*t) = (s*t)*(ε*t^(d-1))))
    (mul_le_mul_of_nonneg_right hw (by positivity))

theorem sharp_window (hd : 1 ≤ d) (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (c : Cut) {s t ε : ℝ} (hs : 0 < s) (ht : s < t) (he : 0 < ε)
    (ha : |shiftError hS hR t (t+s)| ≤ ε*s*t^d)
    (hb : |shiftError hS hR t (t-s)| ≤ ε*s*t^d) :
    |count R.μ c 1 t - count S.μ c 1 t| ≤
      count S.μ c 1 (t+s) - count S.μ c 1 (t-s) + ε*t^(d-1) := by
  have hu := hs.trans ht
  have hh : t^2 ≤ (t+s)^2 := by nlinarith
  have hl : (t-s)^2 ≤ t^2 := by nlinarith
  have hi := compare_margin hd hu hs he (show s*t ≤ (t+s)^2-t^2 by nlinarith)
    ((bracket_gap hS hR c hh).1.trans (le_trans (le_abs_self _) ha))
  have hj := compare_margin hd hu hs he (show s*t ≤ t^2-(t-s)^2 by nlinarith)
    (z:=count S.μ c 1 (t-s) - count R.μ c 1 t) (by
      have hk := (bracket_gap hS hR c hl).2
      have hn := (le_abs_self _).trans hb
      unfold shiftError at hk hn
      linarith)
  exact abs_le.mpr ⟨by linarith [count_mono hS c hh],by linarith [count_mono hS c hl]⟩

end Weyl.Riesz
