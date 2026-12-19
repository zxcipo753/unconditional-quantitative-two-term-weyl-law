module
public import TwoTermWeylLawLean.Upgrade58.WindowFree
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem Realization.integrable (hS : Realization Ω D T S) (c : Cut) (r : ℝ) :
    Integrable (diagonal S c r) (dx Ω) := by
  rw [show diagonal S c r = fun x =>
    ∑ j ∈ (hS.finite c r).toFinset, ‖(S.φ j).f x‖^2 from
      funext fun x => diagonal_finite c r x (hS.finite c r)]
  exact integrable_finsetSum _ fun i _ => (hS.1 i).1.choose.1.1.norm.integrable_sq

theorem traceClose.l1 {hS : Realization Ω D T S} {hR : Realization Ω D U R}
    {c : Cut} {r ε : ℝ} (h : traceClose hS hR c r ε) (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    (∫ x, |diagonal R c r x - diagonal S c r x| ∂dx Ω) ≤ ε*r^(d-1) := by
  let g : ℝ → ℂ := fun t => if 0 ≤ t then 1 else -1
  have hg : Measurable g := measurable_const.ite measurableSet_Ici measurable_const
  let f := fun x => g (diagonal R c r x - diagonal S c r x)
  have hf (x) : ‖f x‖ ≤ 1 := by unfold f g; split <;> simp
  have hm : MemLp f ⊤ (dx Ω) := memLp_top_of_bound
    (hg.comp_aemeasurable ((hR.integrable c r).sub (hS.integrable c r)).aemeasurable).aestronglyMeasurable
      1 (Eventually.of_forall hf)
  have hn : lpNorm f ⊤ (dx Ω) ≤ 1 := by
    by_cases hz : dx Ω = 0
    · simp [hz]
    refine (lpNorm_mono_real (memLp_top_of_bound aestronglyMeasurable_const
      1 (Eventually.of_forall fun _ => by simp)) hf).trans ?_
    rw [lpNorm_const (by simp) hz]
    simp
  have aux {k : V d → ℝ} (hk : Integrable k (dx Ω)) :
      Integrable (fun x => f x * (k x : ℂ)) (dx Ω) := by
    refine hk.mono (hm.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hk.aestronglyMeasurable))
        (Eventually.of_forall fun x => ?_)
    rw [norm_mul,Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf x)
  have he := (h.test hm).trans (mul_le_of_le_one_left (by positivity) hn)
  rw [← integral_sub (aux (hR.integrable c r)) (aux (hS.integrable c r))] at he
  have hi (x) : f x * (diagonal R c r x : ℂ) - f x * (diagonal S c r x : ℂ) =
      (|diagonal R c r x - diagonal S c r x| : ℝ) := by
    rw [← mul_sub,← Complex.ofReal_sub]
    unfold f g
    split
    · next h => rw [abs_of_nonneg h,one_mul]
    · next h => rw [abs_of_neg (lt_of_not_ge h),Complex.ofReal_neg,neg_one_mul]
  simp_rw [hi] at he
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg
    (integral_nonneg fun _ => abs_nonneg _)] at he
  exact he

end Weyl.Upgrade58.NonlocalRobinTraceNorm

