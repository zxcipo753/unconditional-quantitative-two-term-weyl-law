module

public import TwoTermWeylLawLean.SpectralInvariance
public import TwoTermWeylLawLean.PacketReduction

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexConjugate

namespace Weyl

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

theorem count_left (hS : BasisFor Ω D σ S) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ s in 𝓝[<] t, count S.μ .closed 1 s = count S.μ .strict 1 t := by
  filter_upwards [below_left hS ht] with s hs
  simpa only [count,mul_one,pow_one,below] using congrArg (fun I : Set ℕ => (I.ncard : ℝ)) hs

/-- Passing to the left limit costs an arbitrarily small amount in β.
This avoids assuming continuity of the measure of a near-return set. -/
theorem restricted_strict (hΩ : Domain Ω) {w : Wall} (hS : BasisFor Ω (w.D Ω) 0 S)
    {β γ : ℝ} (hβ : β < γ) (h : Restricted Ω γ (err Ω w S .closed)) :
    Restricted Ω β (err Ω w S .strict) := by
  obtain ⟨A,a,m,hA,ha,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨A,a/2,m,hA,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,eventually_gt_atTop N] with t ht hNt
  have hp : 0 < t := by linarith
  let f := fun s : ℝ => |count S.μ .strict 1 t - Weyl.a d * vol Ω * s^d -
    w.sign * b d * surf Ω * s^(d-1)| / s^(d-1)
  have hf : Tendsto f (𝓝[<] t) (𝓝 (normalized d (err Ω w S .strict) t)) := by
    change Tendsto f _ (𝓝 (f t))
    apply ContinuousAt.continuousWithinAt
    unfold f
    fun_prop (disch := positivity)
  have he : ∀ᶠ s in 𝓝[<] t, N < s ∧ f s = normalized d (err Ω w S .closed) s := by
    filter_upwards [count_left hS hp,(lt_mem_nhds hNt).filter_mono nhdsWithin_le_nhds]
      with s hs hn
    exact ⟨hn,by simp only [normalized,err,remainder,hs,f]⟩
  constructor
  · apply le_of_tendsto hf
    filter_upwards [he] with s hs
    exact hs.2.le.trans (hN s hs.1.le).1
  intro L hL hl
  have h₁ : ∀ᶠ s in 𝓝 t, (L:ℝ) < a * Real.log s := by
    have hc : ContinuousAt (fun s => a * Real.log s) t := by fun_prop (disch := positivity)
    exact hc.eventually (lt_mem_nhds (show (L:ℝ) < a * Real.log t by
      nlinarith [Real.log_pos ht]))
  have h₂ : ∀ᶠ s in 𝓝 t, s^(-γ) < t^(-β) := by
    have hc : ContinuousAt (fun s : ℝ => s^(-γ)) t := continuousAt_id.rpow_const (Or.inl hp.ne')
    exact hc.eventually (gt_mem_nhds (Real.rpow_lt_rpow_of_exponent_lt ht (neg_lt_neg hβ)))
  apply le_of_tendsto hf
  filter_upwards [he,h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds]
    with s hs hs₁ hs₂
  refine hs.2.le.trans (((hN s hs.1.le).2 L hL hs₁.le).trans (mul_le_mul_of_nonneg_left ?_ hA.le))
  unfold dynamicCost
  exact add_le_add le_rfl (integral_mono_of_nonneg (Eventually.of_forall fun _ => W_nonneg)
    (W_integrable hΩ (measurable_W hΩ.2.2.1 _ _)) (Eventually.of_forall fun _ => W_mono le_rfl hs₂.le))

def ClosedObservation : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ (w : Wall) (β : ℝ), 0 < β → β < 1/2 →
    ∃ S, BasisFor Ω (w.D Ω) 0 S ∧ Restricted Ω β (err Ω w S .closed)

theorem theoremC_iff_closed : TheoremC ↔ ClosedObservation := by
  rw [dynamic_iff_restricted]
  constructor
  · intro h d Ω ho w β hb hb'
    obtain ⟨⟨S,hS⟩,hr⟩ := h d Ω ho w β hb hb'
    exact ⟨S,hS,hr S hS .closed⟩
  intro h d Ω ho w β hb hb'
  refine ⟨Boundary.wall_basis ho w,fun S hS c => ?_⟩
  have hc (γ : ℝ) (hg : 0 < γ) (hg' : γ < 1/2) : Restricted Ω γ (err Ω w S .closed) := by
    obtain ⟨R,hR,hr⟩ := h d Ω ho w γ hg hg'
    unfold err
    rw [count_change ho.2.2.1 hS hR]
    exact hr
  cases c
  · exact hc β hb hb'
  · obtain ⟨γ,hg,hg'⟩ := exists_between hb'
    exact restricted_strict ho hS hg (hc γ (hb.trans hg) hg')

theorem theoremC_of_closed_packets
    (h : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ (w : Wall) (β : ℝ), 0 < β → β < 1/2 →
      ∃ S, BasisFor Ω (w.D Ω) 0 S ∧ Budget.PacketEstimate Ω β (err Ω w S .closed)) :
    TheoremC := by
  apply theoremC_iff_closed.mpr
  intro d Ω ho w β hb hb'
  obtain ⟨S,hS,hp⟩ := h d Ω ho w β hb hb'
  exact ⟨S,hS,Budget.restricted_of_packets ho hp⟩

end Weyl
