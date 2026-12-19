module
public import TwoTermWeylLawLean.Upgrade58.NaturalMass

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

theorem trim (hΩ : Domain Ω) {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, ∀ (r : ℝ), 0 < r → ∀ (k : V d → ℝ), ContDiff ℝ ∞ k →
      (∀ x, 0 ≤ k x) → (∀ i x, |slope k i x| ≤ r*k x) →
      ∃ w : V d → ℝ, ContDiff ℝ ∞ w ∧
      (∀ x, |w x| ≤ k x) ∧ (∀ i x, |slope w i x| ≤ L*r*k x) ∧
      (∀ y ∈ frontier Ω, w y = 0) ∧ (∀ x ∈ Ω, a/r ≤ sd Ω x → w x = k x) ∧
      (∫ x, w x^2 ∂dx Ω) ≤ ∫ x, k x^2 ∂dx Ω := by
  obtain ⟨L,hL,g⟩ := inner_cut hΩ
  refine ⟨1+L/a,fun r hr k hk hn hs => ?_⟩
  obtain ⟨j,hj,hj₁,hj₂,hj₃,hj₄⟩ := g (a/r) (by positivity)
  have hle (x) : |(j*k) x| ≤ k x := by
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hn x)]
    exact mul_le_of_le_one_left (hn x) (hj₁ x)
  refine ⟨j*k,hj.mul hk,hle,?_,fun y hy => by simp [hj₂ y hy],
    fun x hx ht => by simp [hj₃ x hx ht],?_⟩
  · intro i x
    unfold Upgrade58.NonlocalRobinTraceNorm.slope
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
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi'
      (Eventually.of_forall fun x => ?_)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hle x) 2

/-- Uniform in the spatial weight, which can vary with frequency. -/
theorem weighted_budget (hΩ : Domain Ω) (hD : MeasurableSet D) (hs : BasisFor Ω D 0 S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ r : ℝ in atTop, ∀ (k : V d → ℝ), ContDiff ℝ ∞ k →
      (∀ x, 0 ≤ k x) → (∀ i x, |slope k i x| ≤ r*k x) →
      (∫ x, k x^2 * diagonal S .closed r x ∂dx Ω) ≤ B*(∫ x, k x^2 ∂dx Ω)*r^d := by
  have hS := (constantOp_iff hD 0).mpr hs
  obtain ⟨C,a,hC,ha,hc⟩ := collar_absorb hΩ
  obtain ⟨L,h⟩ := trim hΩ ha
  let H := 2+d*L^2
  have hH : 0 < H := by unfold H; positivity
  let F := C*H+1
  have hF : 0 < F := by unfold F; positivity
  have hf : 2*C*H ≤ F^2 := by unfold F; nlinarith [sq_nonneg (C*H)]
  have hu : 0 ≤ unitVolume d := measureReal_nonneg
  refine ⟨2*C*F^d*unitVolume d,by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop 1] with r hc' hr
  have hp := lt_of_lt_of_le zero_lt_one hr
  intro k hk hn hk₂
  obtain ⟨w,hw,hw₁,hw₂,hz,he,hi⟩ := h r hp k hk hn hk₂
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
  let A := ∫ x, k x^2 ∂dx Ω
  have ht := tail_absorb hC hF hp hf h₀ h₁ h₂ (hi.trans_eq
    (show A = A*r/r from (mul_div_cancel_right₀ _ hp.ne').symm))
    (columns hΩ hS hw.continuous v hv I (mul_pos hF hp))
  have heq : (∫ x, k x^2 * diagonal S .closed r x ∂dx Ω) = ∑ i ∈ I, m i := by
    simp only [diagonal_finite .closed r _ (finite_below hs .closed r),Finset.mul_sum]
    have hi' (i) : Integrable (fun x => k x^2 * ‖(S.φ i).f x‖^2) (dx Ω) := by
      refine (scaled hΩ hk (hs.1 i).1).1.1.norm.integrable_sq.congr
        (Eventually.of_forall fun x => ?_)
      simp [scaleField,mul_pow,sq_abs]
    rw [integral_finsetSum _ (fun i _ => hi' i)]
    simp only [m,mass,scaleField,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rfl
  rw [heq]
  exact le_of_mul_le_mul_left (ht.trans_eq (by unfold A; ring)) hp

end Weyl.Packets
