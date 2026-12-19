module
public import TwoTermWeylLawLean.Upgrade58.MatchedCuts
public import TwoTermWeylLawLean.Upgrade58.CollarAbsorb
public import TwoTermWeylLawLean.Upgrade58.WallBudget
public import TwoTermWeylLawLean.Upgrade58.TailAbsorb
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


open Metric
private theorem wide_profile (hΩ : Domain Ω) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℝ, 0 < r → ∃ k : V d → ℝ, ContDiff ℝ ∞ k ∧
      (∀ x, 0 ≤ k x) ∧ (∀ y ∈ frontier Ω, 1 ≤ k y) ∧
      (∀ x ∈ Ω, sd Ω x ≤ 1/r → exp (-1) ≤ k x) ∧
      (∀ i x, |slope k i x| ≤ r*k x) ∧ (∫ x, k x^2 ∂dx Ω) ≤ A/r := by
  obtain ⟨A,hA,ha⟩ := layer_exp hΩ
  refine ⟨exp 4 * A,by positivity,fun r hr => ?_⟩
  obtain ⟨f,hf,he,hd⟩ := distance_smooth Ω (inv_pos.mpr hr)
  let g := fun x => 1 + (-r)*f x
  let k := fun x => exp (g x)
  have hg : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_const.mul hf)
  have hk : ContDiff ℝ ∞ k := Real.contDiff_exp.comp hg
  have hl (x) : |r*f x - r*infDist x Ωᶜ| ≤ 1 := by
    rw [← mul_sub,abs_mul,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (he x) hr.le).trans_eq (mul_inv_cancel₀ hr.ne')
  refine ⟨k,hk,fun x => (exp_pos _).le,?_,?_,?_,?_⟩
  · intro y hy
    have hh := (abs_le.mp (hl y)).2
    rw [infDist_zero_of_mem (outside_frontier hΩ.2.2.1 hy)] at hh
    exact one_le_exp_iff.mpr (by unfold g; linarith)
  · intro x hx hh
    rw [sd_inside hx,le_div_iff₀ hr] at hh
    exact exp_le_exp.mpr (by unfold g; linarith [(abs_le.mp (hl x)).2])
  · intro i x
    have h := (((hf.differentiable (by simp) x).hasFDerivAt.const_mul (-r)).const_add 1).exp
    have hx : |fderiv ℝ f x (axis i)| ≤ 1 := by
      simpa [axis] using ((fderiv ℝ f x).le_opNorm (axis i)).trans
        (mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _))
    unfold slope k
    rw [show (fun x => exp (g x)) = (fun x => exp (1 + -r * f x)) from rfl,h.fderiv]
    change |exp (g x) * (-r * fderiv ℝ f x (axis i))| ≤ _
    rw [abs_mul,abs_of_pos (exp_pos _),abs_mul,abs_neg,abs_of_pos hr,mul_comm r (exp _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le hx) (exp_pos _).le
  · have hi : Integrable (fun x => k x ^ 2) (dx Ω) :=
      (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
        (Complex.ofRealCLM.continuous.comp hk.continuous)).norm.integrable_sq.congr
        (Eventually.of_forall fun x => by simp [sq_abs])
    have hj : Integrable (fun x => exp (-r * sd Ω x)) (dx Ω) := by
      have := finite_dx hΩ.2.2.2.1
      refine (integrable_const (1:ℝ)).mono
        ((continuous_const.mul (Collar.sd_cont Ω)).rexp.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
      rw [Real.norm_of_nonneg (exp_pos _).le,norm_one,exp_le_one_iff,sd_inside hx]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) infDist_nonneg
    refine (integral_mono_ae hi (hj.const_mul (exp 4)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
      change exp (g x)^2 ≤ exp 4 * exp (-r * sd Ω x)
      rw [sq,← exp_add,← exp_add,exp_le_exp,sd_inside hx]
      unfold g
      linarith [(abs_le.mp (hl x)).1,mul_nonneg hr.le (infDist_nonneg (x := x) (s := Ωᶜ))]
    · rw [integral_const_mul,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (ha r hr) (exp_pos _).le

private theorem wide_cuts (hΩ : Domain Ω) {a : ℝ} (ha : 0 < a) :
    ∃ A L : ℝ, 0 ≤ A ∧ ∀ r : ℝ, 0 < r → ∃ k w : V d → ℝ,
      ContDiff ℝ ∞ k ∧ ContDiff ℝ ∞ w ∧ (∀ x, 0 ≤ k x) ∧
      (∀ y ∈ frontier Ω, 1 ≤ k y) ∧
      (∀ x ∈ Ω, sd Ω x ≤ 1/r → exp (-1) ≤ k x) ∧
      (∫ x, k x^2 ∂dx Ω) ≤ A/r ∧ (∀ i x, |slope k i x| ≤ r*k x) ∧
      (∀ x, |w x| ≤ k x) ∧ (∀ i x, |slope w i x| ≤ L*r*k x) ∧
      (∀ y ∈ frontier Ω, w y = 0) ∧ (∀ x ∈ Ω, a/r ≤ sd Ω x → w x = k x) ∧
      (∫ x, w x^2 ∂dx Ω) ≤ A/r := by
  obtain ⟨A,hA,h⟩ := wide_profile hΩ
  obtain ⟨L,hL,g⟩ := inner_cut hΩ
  refine ⟨A,1+L/a,hA,fun r hr => ?_⟩
  obtain ⟨k,hk,hn,hb,hb₁,hs,hi⟩ := h r hr
  obtain ⟨j,hj,hj₁,hj₂,hj₃,hj₄⟩ := g (a/r) (by positivity)
  have hle (x) : |(j*k) x| ≤ k x := by
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hn x)]
    exact mul_le_of_le_one_left (hn x) (hj₁ x)
  refine ⟨k,j*k,hk,hj.mul hk,hn,hb,hb₁,hi,hs,hle,?_,fun y hy => by simp [hj₂ y hy],
    fun x hx ht => by simp [hj₃ x hx ht],?_⟩
  · intro i x
    unfold slope
    rw [((hj.differentiable (by simp) x).hasFDerivAt.mul
      (hk.differentiable (by simp) x).hasFDerivAt).fderiv]
    change |j x*slope k i x + k x*slope j i x| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hn x)]
    refine (add_le_add (mul_le_mul (hj₁ x) (hs i x) (abs_nonneg _) zero_le_one)
      (mul_le_mul_of_nonneg_left (hj₄ i x) (hn x))).trans_eq ?_
    field_simp
  · have hi' : Integrable (fun x => k x^2) (dx Ω) := by
      have hm := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (Complex.continuous_ofReal.comp hk.continuous)
      exact hm.norm.integrable_sq.congr (Eventually.of_forall fun x => by simp [sq_abs])
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi'
      (Eventually.of_forall fun x => ?_)).trans hi
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hle x) 2

/-- One wavelength of boundary mass, with the same smooth weight for all modes.
Both constants and the large-frequency threshold are uniform in the partition. -/
theorem wavelength (hΩ : Domain Ω) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ r : ℝ in atTop,
      ∃ k : V d → ℝ, ContDiff ℝ ∞ k ∧ (∀ x, 0 ≤ k x) ∧
        (∀ y ∈ frontier Ω, 1 ≤ k y) ∧
        (∀ x ∈ Ω, sd Ω x ≤ 1/r → exp (-1) ≤ k x) ∧
        (∫ x, k x^2 ∂dx Ω) ≤ A/r ∧ (∀ i x, |slope k i x| ≤ r*k x) ∧
        ∀ {D : Set (V d)} {S : Spectrum d}, MeasurableSet D →
        ∀ hS : Realization Ω D (constantOp Ω 0) S,
        r*(∑ i ∈ lowSet hS .closed r, mass Ω (scaleField k (S.φ i)).f) ≤ B*r^d := by
  obtain ⟨C,a,hC,ha,hc⟩ := collar_absorb hΩ
  obtain ⟨A,L,hA,h⟩ := wide_cuts hΩ ha
  let H := 2+d*L^2
  have hH : 0 < H := by unfold H; positivity
  let F := C*H+1
  have hF : 0 < F := by unfold F; positivity
  have hf : 2*C*H ≤ F^2 := by unfold F; nlinarith [sq_nonneg (C*H)]
  have hu : 0 ≤ unitVolume d := measureReal_nonneg
  refine ⟨A,2*C*F^d*unitVolume d*A,hA,by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop 1] with r hc' hr
  have hp := lt_of_lt_of_le zero_lt_one hr
  obtain ⟨k,w,hk,hw,hn,hk₁,hwid,hkint,hk₂,hw₁,hw₂,hz,he,hi⟩ := h r hp
  refine ⟨k,hk,hn,hk₁,hwid,hkint,hk₂,?_⟩
  intro D S hD hS
  have hs := (constantOp_iff hD 0).mp hS
  have hg (i) : Essential Ω (frontier Ω) (scaleField w (S.φ i)) := by
    refine ⟨(scaled hΩ hw (hs.1 i).1).1,?_⟩
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
    simp [scaleField,hz y hy]
  let v := fun i => liftField hΩ.2.2.1 hΩ.2.2.2.1 (hg i)
  have hv (i) : ⇑(incl Ω (v i)) =ᵐ[dx Ω] (scaleField w (S.φ i)).f :=
    incl_lift _ _ (hg i)
  let I := lowSet hS .closed r
  have hm (i) (hi : i ∈ I) := in_low hS .closed r hi
  let m := fun i => mass Ω (scaleField k (S.φ i)).f
  have h₁ : (∑ i ∈ I, m i) ≤ C*(∑ i ∈ I, ‖incl Ω (v i)‖^2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => hc' (hs.1 i) (hm i hi) hk hn hk₂ _ ?_
    filter_upwards [hv i,ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx hx' ht
    rw [hx]
    simp only [scaleField,he x hx' ht]
  have h₂ : (∑ i ∈ I, ‖v i‖^2) ≤ H*r^2*(∑ i ∈ I, m i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      energy_budget hΩ (hs.1 i) hr (hm i hi) hk.continuous hw hw₁ hw₂
  have h₀ : 0 ≤ ∑ i ∈ I, m i :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  exact  tail_absorb hC hF hp hf h₀ h₁ h₂ hi (columns hΩ hS hw.continuous v hv I
    (mul_pos hF hp))

end Weyl.Upgrade58.NonlocalRobinTraceNorm
