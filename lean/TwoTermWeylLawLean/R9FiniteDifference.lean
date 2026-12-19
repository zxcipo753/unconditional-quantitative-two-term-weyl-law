module
public import TwoTermWeylLawLean.R9Bracket

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {T : Operator Ω} {S : Spectrum d}
  {w k : V d → ℝ} {r : ℝ}

def loss (d : ℕ) (C m : ℝ) :=
  2*C*2^(d+1) + a d*m*d*2^(d-1)

theorem difference (hΩ : Domain Ω) {C s t x : ℝ} (hC : 0 ≤ C) (hx₀ : 1 ≤ x)
    (hs : 0 ≤ s) (hl : s ≤ x) (hu : x ≤ t) (hw : t-s = Real.sqrt x)
    (h : Realization Ω D T S)
    (hs' : |total h s - bulk d (vol Ω) s| ≤ C*s^(d+1))
    (ht' : |total h t - bulk d (vol Ω) t| ≤ C*t^(d+1)) :
    |total h t - total h s - a d*vol Ω*x^d*(t^2-s^2)| ≤
      loss d C (vol Ω)*x^(d-1)*Real.sqrt x*(t^2-s^2) := by
  have hx : 0 < x := by linarith
  have hd := hΩ.1
  have ha := coefficient_pos d
  have hv : 0 ≤ vol Ω := measureReal_nonneg
  have hq := Real.sqrt_pos.mpr hx
  have ht : s < t := by linarith
  have hb : t ≤ 2*x := by
    have hx' : Real.sqrt x ≤ x := (Real.sqrt_le_iff.mpr ⟨hx.le,by nlinarith⟩)
    linarith
  have hp : 0 < t^2-s^2 := by nlinarith
  obtain ⟨u,hm,he⟩ := bulk_slope d (vol Ω) hs ht
  have hi : |u^d-x^d| ≤ Real.sqrt x*d*(2*x)^(d-1) := by
    refine (abs_pow_sub_pow_le u x d).trans ?_
    have h₁ : |u-x| ≤ Real.sqrt x := abs_le.mpr ⟨by linarith [hm.1],by linarith [hm.2]⟩
    have h₂ : max |u| |x| ≤ 2*x := by
      rw [abs_of_pos (hs.trans_lt hm.1),abs_of_pos hx]
      exact max_le (hm.2.le.trans hb) (by linarith)
    gcongr
  have hw' : Real.sqrt x*x ≤ t^2-s^2 := by
    rw [← hw,show t^2-s^2=(t-s)*(t+s) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ht.le)
  have hj : x^(d+1) ≤ x^(d-1)*Real.sqrt x*(t^2-s^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw' (by positivity))
    rw [show d+1=d-1+2 by omega,pow_add]
    have he' := Real.sq_sqrt hx.le
    exact le_of_eq (by linear_combination -x^(d-1)*x * he')
  have hr : |(total h t-bulk d (vol Ω) t) - (total h s-bulk d (vol Ω) s)| ≤
      2*C*2^(d+1)*x^(d-1)*Real.sqrt x*(t^2-s^2) := by
    refine (abs_sub _ _).trans ((add_le_add ht' hs').trans ?_)
    have hz : 0 ≤ t := hx.le.trans hu
    refine le_trans (b:=C*(2*x)^(d+1) + C*(2*x)^(d+1)) ?_ ?_
    · have hsb := ht.le.trans hb
      gcongr
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hj (show 0 ≤ C*2^(d+1) by positivity)]
  have hc : |bulk d (vol Ω) t - bulk d (vol Ω) s - a d*vol Ω*x^d*(t^2-s^2)| ≤
      a d*vol Ω*d*2^(d-1)*x^(d-1)*Real.sqrt x*(t^2-s^2) := by
    rw [he,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (mul_nonneg ha.le hv),abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity))
      hp.le).trans_eq ?_
    rw [mul_pow]
    ring
  refine le_trans (le_of_eq (congrArg abs (show _ =
      (total h t-bulk d (vol Ω) t) - (total h s-bulk d (vol Ω) s) +
      (bulk d (vol Ω) t - bulk d (vol Ω) s - a d*vol Ω*x^d*(t^2-s^2)) by ring))) ?_
  refine (abs_add_le _ _).trans ((add_le_add hr hc).trans_eq ?_)
  unfold loss
  ring

end Weyl.Riesz
