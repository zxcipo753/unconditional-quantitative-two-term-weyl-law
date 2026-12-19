module
public import TwoTermWeylLawLean.Upgrade58.ColumnBessel
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem tail_absorb {C F H A r M X Y W : ℝ} (hC : 0 < C) (hF : 0 < F)
    (hr : 0 < r) (hf : 2*C*H ≤ F^2) (hm : 0 ≤ M) (hx : M ≤ C*X)
    (hy : Y ≤ H*r^2*M) (hw : W ≤ A/r)
    (hc : X ≤ (F*r)^d*unitVolume d*W + Y/(F*r)^2) :
    r*M ≤ 2*C*F^d*unitVolume d*A*r^d := by
  have hu : 0 ≤ unitVolume d := measureReal_nonneg
  have h₁ : C*(Y/(F*r)^2) ≤ M/2 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    calc
      _ ≤ 2*C*H*(r^2*M) := by
        have h := mul_le_mul_of_nonneg_left hy hC.le
        linarith only [h]
      _ ≤ F^2*(r^2*M) := mul_le_mul_of_nonneg_right hf (by positivity)
      _ = _ := by ring
  have h₂ : M ≤ 2*C*((F*r)^d*unitVolume d*(A/r)) := by
    have he := mul_le_mul_of_nonneg_left (hc.trans (add_le_add
      (mul_le_mul_of_nonneg_left hw (by positivity)) le_rfl)) hC.le
    linarith only [hx,h₁,he]
  refine (mul_le_mul_of_nonneg_left h₂ hr.le).trans_eq ?_
  rw [mul_pow]
  field_simp

end Weyl.Upgrade58.NonlocalRobinTraceNorm

