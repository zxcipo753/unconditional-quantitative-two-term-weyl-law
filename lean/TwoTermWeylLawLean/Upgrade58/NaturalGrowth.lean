module
public import TwoTermWeylLawLean.Upgrade58.NaturalMass
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


/-- Polynomial growth of the counting function without an asymptotic input. -/
theorem natural_growth (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hS : Realization Ω D (constantOp Ω 0) S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ r : ℝ in atTop, count S.μ .closed 1 r ≤ B*r^d := by
  have hs := (constantOp_iff hD 0).mp hS
  obtain ⟨C,a,hC,ha,hc⟩ := collar_absorb hΩ
  obtain ⟨L,hL,h⟩ := inner_cut hΩ
  let H := 2+d*(L/a)^2
  have hH : 0 < H := by unfold H; positivity
  let F := C*H+1
  have hF : 0 < F := by unfold F; positivity
  have hf : 2*C*H ≤ F^2 := by unfold F; nlinarith [sq_nonneg (C*H)]
  have hu : 0 ≤ unitVolume d := measureReal_nonneg
  have hvol : 0 ≤ vol Ω := measureReal_nonneg
  refine ⟨2*C*F^d*unitVolume d*vol Ω,by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop 1] with r hc' hr
  have hp := lt_of_lt_of_le zero_lt_one hr
  obtain ⟨w,hw,hw₁,hz,he,hw₂⟩ := h (a/r) (by positivity)
  have hg (i) : Essential Ω (frontier Ω) (scaleField w (S.φ i)) := by
    refine ⟨(scaled hΩ hw (hs.1 i).1).1,?_⟩
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
    simp [scaleField,hz y hy]
  let v := fun i => liftField hΩ.2.2.1 hΩ.2.2.2.1 (hg i)
  have hv (i) : ⇑(incl Ω (v i)) =ᵐ[dx Ω] (scaleField w (S.φ i)).f :=
    incl_lift _ _ (hg i)
  let I := lowSet hS .closed r
  have hm (i) (hi : i ∈ I) := in_low hS .closed r hi
  let k := fun _ : V d => (1:ℝ)
  have hm₁ (i) : mass Ω (scaleField k (S.φ i)).f = 1 := by
    have hh : ⇑(modeVector hS i) =ᵐ[dx Ω] (scaleField k (S.φ i)).f := by
      filter_upwards [(hS.1 i).1.choose.1.1.coeFn_toLp] with x hx
      simpa [k,scaleField,modeVector,fieldL2] using hx
    rw [← Clamped.mass_eq hh,(mode_orth hS).norm_eq_one i,one_pow]
  have h₀ : count S.μ .closed 1 r = ∑ i ∈ I, mass Ω (scaleField k (S.φ i)).f := by
    simp [hm₁,I,low_count hS]
  have h₁ : count S.μ .closed 1 r ≤ C*(∑ i ∈ I, ‖incl Ω (v i)‖^2) := by
    rw [h₀,Finset.mul_sum]
    have hk : ∀ i x, |slope k i x| ≤ r*k x := by simp [slope,k,hp.le]
    refine Finset.sum_le_sum fun i hi => hc' (hs.1 i) (hm i hi) contDiff_const
      (fun _ => zero_le_one) hk _ ?_
    filter_upwards [hv i,ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx hx' ht
    rw [hx]
    simp only [scaleField,he x hx' ht]
  have h₂ : (∑ i ∈ I, ‖v i‖^2) ≤ H*r^2*count S.μ .closed 1 r := by
    rw [h₀,Finset.mul_sum]
    have hk (i x) : |slope w i x| ≤ L/a*r*k x :=
      (hw₂ i x).trans_eq (by unfold k; field_simp)
    exact Finset.sum_le_sum fun i hi =>
      energy_budget hΩ (hs.1 i) hr (hm i hi) continuous_const hw hw₁ hk
  have hi : (∫ x, w x^2 ∂dx Ω) ≤ vol Ω*r/r := by
    have := finite_dx hΩ.2.2.2.1
    rw [mul_div_cancel_right₀ _ hp.ne']
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (integrable_const (1:ℝ)) (Eventually.of_forall fun x => ?_)).trans_eq ?_
    · simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw₁ x) 2
    · simp [dx,vol,Measure.real]
  have ht := tail_absorb hC hF hp hf (by unfold count; positivity) h₁ h₂ hi
    (columns hΩ hS hw.continuous v hv I (mul_pos hF hp))
  exact le_of_mul_le_mul_left (ht.trans_eq (by ring)) hp

end Weyl.Upgrade58.NonlocalRobinTraceNorm

