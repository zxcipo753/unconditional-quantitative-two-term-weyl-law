module
public import TwoTermWeylLawLean.RightProjector
@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl
variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

/-- Only rational frequencies and exponents, and observation lengths which
are powers of two. There is no separate fixed-time remainder hypothesis. -/
def SparseObservation : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ (w : Wall) (γ : ℚ),
    0 < (γ:ℝ) → (γ:ℝ) < 1/2 → ∃ S, BasisFor Ω (w.D Ω) 0 S ∧
      ∃ (A a : ℝ) (m : ℕ), 0 < A ∧ 0 < a ∧ ∀ᶠ s : ℝ in atTop,
        s ∈ range ((↑) : ℚ → ℝ) → ∀ n : ℕ, m ≤ 2^n → ((2^n : ℕ):ℝ) ≤ a * Real.log s →
        normalized d (err Ω w S .closed) s ≤ A * dynamicCost Ω γ s (2^n)

theorem dyadic_cost (hΩ : Domain Ω) {β γ t s : ℝ} (ht : 1 < t) (hs : t < s)
    (hb : 0 < β) (hg : β ≤ γ) {j k : ℕ} (hj : 0 < j) (hl : j ≤ k) (hu : k ≤ j*2) :
    dynamicCost Ω γ s j ≤ 2 * dynamicCost Ω β t k := by
  have ht' : 0 < t := by linarith
  have hε : s^(-γ) ≤ t^(-β) :=
    (Real.rpow_le_rpow_of_nonpos ht' hs.le (by linarith : -γ ≤ 0)).trans
      (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith))
  have hi : (∫ z, W Ω j (s^(-γ)) z ∂liouville Ω) ≤ ∫ z, W Ω k (t^(-β)) z ∂liouville Ω :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => W_nonneg)
      (W_integrable hΩ (measurable_W hΩ.2.2.1 _ _)) (Eventually.of_forall fun _ => W_mono hl hε)
  have hp : 0 ≤ ∫ z, W Ω k (t^(-β)) z ∂liouville Ω := integral_nonneg fun _ => W_nonneg
  have hk := hj.trans_le hl
  have hh : 1 / (j:ℝ) ≤ 2 / (k:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast hu
  unfold dynamicCost
  rw [show (2:ℝ) / k = 2 * (1 / k) by ring] at hh
  linarith

theorem sparse_iff_closed : SparseObservation ↔ ClosedObservation := by
  constructor
  · intro h d Ω ho w β hb hb'
    obtain ⟨γ,hg,hg'⟩ := exists_rat_btwn hb'
    obtain ⟨S,hS,A,a,m,hA,ha,h⟩ := h d Ω ho w γ (hb.trans hg) hg'
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    have : IsFiniteMeasure (liouville Ω) := finite_liouville ho.2.2.2.1
    let K := 2*m+1
    let B := 2*A*(1+(liouville Ω).real univ)
    have hB : 2*A ≤ B := le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right measureReal_nonneg)
    have hK : 0 < K := by unfold K; omega
    have hk : ∀ᶠ t in atTop, (K:ℝ) ≤ a * Real.log t := by
      filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((K:ℝ) / a))]
        with t ht
      exact (div_le_iff₀' ha).mp ht
    refine ⟨S,hS,B,a,K,by linarith,ha,?_⟩
    filter_upwards [eventually_gt_atTop N,eventually_gt_atTop 1,hk] with t hn ht htK
    have ht' : 0 < t := by linarith
    have test (k : ℕ) (hl : K ≤ k) (hu : (k:ℝ) ≤ a * Real.log t) :
        normalized d (err Ω w S .closed) t ≤ 2*A*dynamicCost Ω β t k := by
      let n := Nat.log 2 k
      have hj : 2^n ≤ k := Nat.pow_log_le_self 2 (hK.trans_le hl).ne'
      have hj' : k ≤ 2^n*2 := by
        simpa only [pow_succ] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
      apply le_of_rational_right (f := normalized d (err Ω w S .closed))
      · let f := fun s : ℝ => |count S.μ .closed 1 t - Weyl.a d * vol Ω * s^d -
          w.sign * b d * surf Ω * s^(d-1)| / s^(d-1)
        have hf : ContinuousAt f t := by unfold f; fun_prop (disch := positivity)
        change Tendsto _ _ (𝓝 (f t))
        refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [count_right hS ht'] with s hs
        simp only [normalized,err,remainder,hs,f]
      filter_upwards [self_mem_nhdsWithin] with s hs
      intro hr
      have hs' : t < s := hs
      have hle := hu.trans (mul_le_mul_of_nonneg_left (Real.log_le_log ht' hs'.le) ha.le)
      have h₀ := hN s (hn.trans hs').le hr n (by unfold K at hl; omega)
        ((Nat.cast_le.mpr hj).trans hle)
      refine h₀.trans ?_
      rw [mul_comm 2 A,mul_assoc]
      exact mul_le_mul_of_nonneg_left (dyadic_cost ho ht hs' hb hg.le (by positivity) hj hj') hA.le
    constructor
    · refine (test K le_rfl htK).trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2*A))
      unfold dynamicCost
      apply add_le_add
      · exact div_le_self zero_le_one (by exact_mod_cast hK : (1:ℝ) ≤ K)
      · have hh := integral_mono (W_integrable ho (measurable_W ho.2.2.1 K (t^(-β))))
          (integrable_const (1:ℝ)) (fun _ => W_le_one)
        simpa only [integral_const,smul_eq_mul,mul_one] using hh
    · intro k hl hu
      exact (test k hl hu).trans (mul_le_mul_of_nonneg_right hB
        (add_nonneg (by positivity) (integral_nonneg fun _ => W_nonneg)))
  · intro h d Ω ho w γ hg hg'
    obtain ⟨S,hS,A,a,m,hA,ha,h⟩ := h d Ω ho w γ hg hg'
    exact ⟨S,hS,A,a,m,hA,ha,h.mono fun _ hs _ n => hs.2 (2^n)⟩

end Weyl
