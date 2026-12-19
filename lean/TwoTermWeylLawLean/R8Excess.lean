module
public import TwoTermWeylLawLean.R8GapBalance
public import TwoTermWeylLawLean.R8GapSize

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

theorem mixed_integral {f g : Func d} {v : Space Ω} (hf : MemLp f 2 (dx Ω))
    (hn : mass Ω f = 1) (hv : ⇑v =ᵐ[dx Ω] g) :
    Integrable (fun x => (conj (f x) * g x).re) (dx Ω) ∧
    (∫ x, |(conj (f x)*g x).re| ∂dx Ω) ≤ ‖v‖ := by
  have hg := (Lp.memLp v).ae_eq hv
  have hi : Integrable (fun x => (conj (f x)*g x).re) (dx Ω) :=
    (hf.star.integrable_mul hg).re
  refine ⟨hi,?_⟩
  let r := ∫ x, |(conj (f x)*g x).re| ∂dx Ω
  have hr : 0 ≤ r := integral_nonneg fun _ => abs_nonneg _
  have hh : 2*r*r ≤ r^2 * mass Ω f + mass Ω g := by
    conv_lhs => arg 2; unfold r
    unfold mass
    rw [← integral_const_mul (2*r),← integral_const_mul (r^2),
      ← integral_add (hf.norm.integrable_sq.const_mul _) hg.norm.integrable_sq]
    refine integral_mono (hi.abs.const_mul _)
      ((hf.norm.integrable_sq.const_mul _).add hg.norm.integrable_sq) fun x => ?_
    have he := Complex.abs_re_le_norm (conj (f x)*g x)
    rw [norm_mul,Complex.norm_conj] at he
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*r by positivity),
      sq_nonneg (r*‖f x‖-‖g x‖)]
  rw [hn,← Clamped.mass_eq hv] at hh
  exact le_of_sq_le_sq (by change r^2 ≤ _; linarith) (norm_nonneg _)

theorem excess_bound (hS : Realization Ω D T S) (hR : Realization Ω D U R) (t : ℝ) :
    Integrable (excess hS hR t) (dx Ω) ∧
    (∫ x, |excess hS hR t x| ∂dx Ω) ≤ gapSize hS hR t := by
  let I := lowSet hR .strict t
  have h (j) := mixed_integral (hR.1 j).1.choose.1.1 (by
    rw [← Clamped.mass_eq (show ⇑(modeVector hR j) =ᵐ[dx Ω] (R.φ j).f from
      (hR.1 j).1.choose.1.1.coeFn_toLp),(mode_orth hR).1 j,one_pow]) (gap_ae hS hR t j)
  have hi : Integrable (excess hS hR t) (dx Ω) :=
    integrable_finsetSum I fun j _ => (h j).1
  refine ⟨hi,(integral_mono hi.abs (integrable_finsetSum I fun j _ => (h j).1.abs)
    (fun x => Finset.abs_sum_le_sum_abs _ _)).trans ?_⟩
  rw [integral_finsetSum I (fun j _ => (h j).1.abs)]
  exact Finset.sum_le_sum fun j _ => (h j).2

end Weyl.Riesz
