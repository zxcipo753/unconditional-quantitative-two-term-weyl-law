module
public import TwoTermWeylLawLean.R8PlateSymbol

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

theorem weighted_square (s : ℝ) (x y : ℂ) :
    s * ‖x+y‖^2 + ‖(s:ℂ)*x-y‖^2 =
      s*(1+s)*‖x‖^2 + (1+s)*‖y‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem plateQ_young {α s : ℝ} (hd : 2 ≤ d)
    (ha : -1 / ((d:ℝ)-1) < α) (hb : α < 1) (hs : 0 < s) (u v : Hess d) :
    plateQ α (u+v) ≤ (1+s)*plateQ α u + ((1+s)/s)*plateQ α v := by
  have h1 : s * sqH (u+v) + sqH ((s:ℂ) • u - v) =
      s*(1+s)*sqH u + (1+s)*sqH v := by
    simp only [sqH,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => weighted_square _ _ _
  have h2 := weighted_square s (trH u) (trH v)
  have hn := plateQ_nonneg hd ha hb ((s:ℂ) • u - v)
  have he : trH ((s:ℂ) • u - v) = (s:ℂ)*trH u - trH v := by
    simp [trH,Finset.sum_sub_distrib,Finset.mul_sum]
  have he' : trH (u+v) = trH u + trH v := by simp [trH,Finset.sum_add_distrib]
  apply le_of_mul_le_mul_left _ hs
  rw [mul_add,← mul_assoc s ((1+s)/s),mul_div_cancel₀ _ hs.ne']
  simp only [plateQ,he,he'] at hn ⊢
  linarith only [hn,congrArg (fun x => (1-α)*x) h1,congrArg (fun x => α*x) h2]

end Weyl.Packets
