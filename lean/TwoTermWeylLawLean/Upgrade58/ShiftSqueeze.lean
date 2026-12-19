module
public import TwoTermWeylLawLean.Upgrade58.CommonShifts
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


/-- Convergence on the rational translates determines the whole local profile,
including the values on either side of a jump. -/
theorem shift_squeeze {u : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    {N : Cut → ℝ → ℝ} (ho : CutOrdered N) {A : ℝ}
    (h : ∀ q : ℚ, Tendsto (fun i => (N .closed (u i + q) - A*(u i)^d) /
      (u i)^(d-1)) atTop (𝓝 (A*(d*(q:ℝ))))) (c : Cut) {s : ℝ} {v : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 s)) :
    Tendsto (fun i => (N c (u i + v i) - A*(u i)^d) / (u i)^(d-1))
      atTop (𝓝 (A*(d*s))) := by
  have hc : Continuous (fun y : ℝ => A*(d*y)) := by fun_prop
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have he : ∀ᶠ y : ℝ in 𝓝[<] s, b < A*(d*y) :=
      (hc.continuousWithinAt (s:=Iio s) (x:=s)).eventually (lt_mem_nhds hb)
    obtain ⟨a,ha,he'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show a < s from ha)
    have hq₀ : b < A*(d*(q:ℝ)) := he' ⟨hq,hq'⟩
    filter_upwards [(h q).eventually (lt_mem_nhds hq₀),hv.eventually (lt_mem_nhds hq'),
      hu.eventually (eventually_gt_atTop (-(q:ℝ))),hu.eventually (eventually_gt_atTop 0)]
      with i hi hi' hp hp'
    change (q:ℝ) < v i at hi'
    exact hi.trans_le (div_le_div_of_nonneg_right
      (sub_le_sub (ho .closed c (u i+q) (u i+v i) (by linarith)
        (by linarith)) le_rfl) (by positivity))
  · intro b hb
    have he : ∀ᶠ y : ℝ in 𝓝[>] s, A*(d*y) < b :=
      (hc.continuousWithinAt (s:=Ioi s) (x:=s)).eventually (gt_mem_nhds hb)
    obtain ⟨a,ha,he'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show s < a from ha)
    have hq₀ : A*(d*(q:ℝ)) < b := he' ⟨hq,hq'⟩
    filter_upwards [(h q).eventually (gt_mem_nhds hq₀),hv.eventually (gt_mem_nhds hq),
      (hu.atTop_add hv).eventually (eventually_gt_atTop 0),hu.eventually (eventually_gt_atTop 0)]
      with i hi hi' hp hp'
    change v i < (q:ℝ) at hi'
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (sub_le_sub (ho c .closed (u i+v i) (u i+q) hp
        (by linarith)) le_rfl) (by positivity)) hi

end Weyl.Upgrade58.NonlocalRobinTraceNorm

