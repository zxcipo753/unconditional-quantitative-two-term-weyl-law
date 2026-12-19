module
public import TwoTermWeylLawLean.R10UnitBand
public import TwoTermWeylLawLean.R7ReflectedGrid

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


open HalfSpace Windows

theorem wall_measurable (Ω : Set (V d)) (w : Wall) : MeasurableSet (w.D Ω) := by
  cases w
  · exact isClosed_frontier.measurableSet
  · exact MeasurableSet.empty

/-- Uniform in the reflected time, without a dynamical assumption. -/
theorem grid_log (hΩ : Domain Ω) (w : Wall) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ∀ {S : Spectrum d} (h : BasisFor Ω (w.D Ω) 0 S) (k : ℝ), 1 ≤ k →
        let δ := 1/k
        let X := a d * vol Ω * t^d
        let Y := scalar w d k * surf Ω * t^(d-1);
        -(C*factor t*t^(d-1)) ≤ secant h (t-δ) t - X - Y ∧
        secant h t (t+δ) - X - Y ≤ C*factor t*t^(d-1) := by
  obtain ⟨A,hA,ha⟩ := unit_band hΩ
  have hb := rimConstant_nonneg d
  let B := (rimConstant d + |w.sign*b d|)*|surf Ω|
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨A+B+1,by positivity,?_⟩
  filter_upwards [ha,eventually_ge_atTop 2] with t he ht
  intro S h k hk δ X Y
  have hp : 0 < t := by linarith
  have hk' : 0 < k := by linarith
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1 := div_le_self zero_le_one hk
  have hf := factor_one hp.le
  have hy : |scalar w d k| ≤ rimConstant d + |w.sign*b d| :=
    (show |scalar w d k| ≤ |scalar w d k - w.sign*b d| + |w.sign*b d| by
      simpa using abs_sub_le (scalar w d k) (w.sign*b d) 0).trans
      (add_le_add ((scalar_rate hΩ.1 w hk').trans (mul_le_of_le_one_right hb hu)) le_rfl)
  have hh : |Y| ≤ B*factor t*t^(d-1) := by
    unfold Y
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < t^(d-1))]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hy (abs_nonneg _)).trans
      (le_mul_of_one_le_right hB hf)) (by positivity)
  have hl := he (wall_measurable Ω w) h .closed (t-δ) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hr := he (wall_measurable Ω w) h .closed (t+δ) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hl' := (secant_bracket h (show 0 ≤ t-δ by linarith) (show t-δ < t by linarith)).1
  have hr' := (secant_bracket h hp.le (show t < t+δ by linarith)).2
  have hpos : 0 ≤ factor t*t^(d-1) := by positivity
  unfold X
  constructor
  · linarith only [hl',(abs_le.mp hl).1,(abs_le.mp hh).2,hpos]
  linarith only [hr',(abs_le.mp hr).2,(abs_le.mp hh).1,hpos]


end Weyl.Fringe
