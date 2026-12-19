module
public import TwoTermWeylLawLean.R10Radial

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


def major (y : ℝ) := (1+‖y‖)^(-(3/2:ℝ))
def clipped (A u y : ℝ) := min u (A*major y)

theorem major_sq (y : ℝ) : major y ^ 2 = (1 / (1+|y|))^3 := by
  unfold major
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+‖y‖),Real.norm_eq_abs,
    show -(3/2:ℝ)*(2:ℕ) = -((3:ℕ):ℝ) by norm_num,Real.rpow_neg (by positivity),
    Real.rpow_natCast,one_div,inv_pow]

theorem major_int : Integrable major := by
  exact integrable_one_add_norm (by norm_num : (Module.finrank ℝ ℝ:ℝ) < 3/2)

theorem clipped_cont (A u : ℝ) : Continuous (clipped A u) := by
  unfold clipped major
  exact continuous_const.min (continuous_const.mul
    ((continuous_const.add continuous_norm).rpow_const (fun x => Or.inl (show 1 + ‖x‖ ≠ (0:ℝ) by positivity))))

theorem nonneg {A u : ℝ} (hA : 0 ≤ A) (hu : 0 ≤ u) (y : ℝ) : 0 ≤ clipped A u y := by
  unfold clipped major
  exact le_min hu (by positivity)

theorem clipped_int {A u : ℝ} (hA : 0 ≤ A) (hu : 0 ≤ u) : Integrable (clipped A u) := by
  refine (major_int.const_mul A).mono' (clipped_cont _ _).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (nonneg hA hu x)]
    exact min_le_right _ _

theorem clipped_small {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun u => ∫ y, clipped A u y) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun u => ∫ y, clipped A u y) (𝓝[>] 0) (𝓝 (∫ _y : ℝ, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => A*major x)
      (Eventually.of_forall fun _ => (clipped_cont _ _).aestronglyMeasurable) _
      (major_int.const_mul A)
    · refine Eventually.of_forall fun y => ?_
      have hh : 0 ≤ A*major y := by unfold major; positivity
      simpa only [clipped,min_eq_left hh] using
        ((show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).min
          (tendsto_const_nhds (x:=A*major y)))
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (nonneg hA (le_of_lt hu) x)]
      exact min_le_right _ _
  rwa [integral_zero] at ht


end Weyl.Fringe
