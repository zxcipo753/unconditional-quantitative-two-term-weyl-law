module

public import TwoTermWeylLawLean.Tubes

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped RealInnerProductSpace Topology ENNReal

namespace Weyl.Upgrade58

variable {d : ℕ} {Ω : Set (V d)}

def AlgebraicWall (Ω : Set (V d)) : Prop :=
  ∃ G : MvPolynomial (Fin d) ℝ, G ≠ 0 ∧
    ∀ y ∈ frontier Ω, MvPolynomial.eval (fun i => y i) G = 0

/-- The chosen intersections can be arbitrary transverse choices. The action
calculation needs only straight unit flights and the two closing equations. -/
theorem positive_action {q : ℕ} {P u : ℕ → V d} {t : ℕ → ℝ}
    (flight : ∀ i ≤ q, P (i+1) = P i + t i • u i)
    (speed : ∀ i ≤ q, ‖u i‖ = 1) (ht : ∀ i ≤ q, 0 < t i)
    (hx : P (q+1) = P 0) (hu : u q = u 0) :
    0 < ∑ i ∈ Finset.range q, ⟪u i - u (i+1), P (i+1)⟫ := by
  let F := fun i => ⟪u i, P i⟫
  have hseg (i : ℕ) (hi : i ≤ q) : ⟪u i, P (i+1)⟫ = F i + t i := by
    rw [flight i hi, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      speed i hi, one_pow, mul_one]
  have hsum : (∑ i ∈ Finset.range q, ⟪u i - u (i+1), P (i+1)⟫) =
      (∑ i ∈ Finset.range q, t i) - (F q - F 0) := by
    rw [← Finset.sum_range_sub F, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sub_left, hseg i (Finset.mem_range.mp hi).le]
    unfold F
    ring
  have hend := hseg q le_rfl
  rw [hx, hu] at hend
  change F 0 = F q + t q at hend
  rw [hsum, hend]
  have hs : 0 ≤ ∑ i ∈ Finset.range q, t i :=
    Finset.sum_nonneg fun i hi => (ht i (Finset.mem_range.mp hi).le).le
  linarith [ht q le_rfl]

/-- Compact projection in the inradius test. The coefficient and center
parameter is shared by every offset, while each path witness can vary. -/
theorem uniform_error_gap {P W X : Type*} [TopologicalSpace P] [T2Space P]
    [TopologicalSpace X] {params : Set P} {paths : Set X}
    (hp : IsCompact params) (hx : IsCompact paths)
    (ok : W → P → X → Prop) (err : W → P → X → ℝ)
    (hc : ∀ w, IsClosed {z : P × X | ok w z.1 z.2})
    (he : ∀ w, Continuous fun z : P × X => err w z.1 z.2)
    (hzero : ∀ p ∈ params, ¬ ∀ w, ∃ x ∈ paths, ok w p x ∧ err w p x ≤ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ params, ¬ ∀ w, ∃ x ∈ paths, ok w p x ∧ err w p x ≤ δ := by
  let K := params ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := hp.prod isCompact_Icc
  let F := fun w => {z : P × ℝ | z ∈ K ∧ ∃ x ∈ paths, ok w z.1 x ∧ err w z.1 x ≤ z.2}
  have hF (w : W) : IsClosed (F w) := by
    let f : (P × ℝ) × X → P × X := fun z => (z.1.1, z.2)
    have hf : Continuous f := by unfold f; fun_prop
    have hk := ((hK.prod hx).inter_right ((hc w).preimage hf)).inter_right
      (isClosed_le ((he w).comp hf) (continuous_snd.comp continuous_fst))
    convert (hk.image continuous_fst).isClosed using 1
    ext z
    constructor
    · rintro ⟨hz,x,hx',ho,hr⟩
      exact ⟨(z,x),⟨⟨⟨hz,hx'⟩,ho⟩,hr⟩,rfl⟩
    · rintro ⟨⟨z,x⟩,⟨⟨⟨hz,hx'⟩,ho⟩,hr⟩,rfl⟩
      exact ⟨hz,x,hx',ho,hr⟩
  let S := K ∩ ⋂ w, F w
  have hs : IsCompact S := hK.inter_right (isClosed_iInter hF)
  by_cases hn : S.Nonempty
  · obtain ⟨⟨p,r⟩,hz,hm⟩ := hs.exists_isMinOn hn continuous_snd.continuousOn
    have hr : 0 < r := by
      by_contra! h
      apply hzero p hz.1.1
      intro w
      obtain ⟨x,hx',ho,hle⟩ := (mem_iInter.mp hz.2 w).2
      exact ⟨x,hx',ho,hle.trans h⟩
    refine ⟨r/2,by positivity,fun p' hp' hh => ?_⟩
    have hr1 : r ≤ 1 := hz.1.2.2
    have hk : (p',r/2) ∈ K := ⟨hp',by constructor <;> dsimp <;> linarith⟩
    have : r ≤ r/2 := hm (show (p',r/2) ∈ S from ⟨hk,mem_iInter.mpr fun w => ⟨hk,hh w⟩⟩)
    linarith
  · refine ⟨1,one_pos,fun p hp' hh => hn ?_⟩
    have hk : (p,1) ∈ K := ⟨hp',zero_le_one,le_rfl⟩
    exact ⟨(p,1),hk,mem_iInter.mpr fun w => ⟨hk,hh w⟩⟩

/-- Loss for hits at singular defining points when the wall sublevel
estimate has exponent θ. This covers both the counting and maximal scales. -/
theorem singular_loss {L C θ : ℝ} {k m : ℕ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hk : (m : ℝ) + 1 ≤ k * θ) :
    C * L * ((L ^ k)⁻¹ : ℝ) ^ θ ≤ C / L ^ m := by
  have hp : 0 < L := by linarith
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast L k, ← Real.rpow_mul hp.le,
    ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc,
    ← pow_succ']
  exact mul_le_mul_of_nonneg_left (by
    rw [← Real.rpow_natCast L (m+1), Nat.cast_add, Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le hL hk) hC

def doubleLog (t : ℝ) := Real.log (Real.log t)

theorem doubleLog_tendsto : Tendsto doubleLog atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

/-- Choosing an integer observation time simultaneously for every period.
The polynomial loss includes the power of the path box size. -/
theorem algebraic_time {B β : ℝ} (hb : 1 ≤ B) (hβ : 0 < β) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, ∃ L ∈ admissibleTimes t,
      c * doubleLog t ≤ L ∧
      ∀ q ≤ L, B ^ q * (L : ℝ) ^ n * exp (-β * Real.log t / B ^ q) ≤ 1 / (L : ℝ)^2 := by
  let a := B + 2
  have ha : 0 < a := by unfold a; linarith
  have hp : 0 < B := by linarith
  have htend : Tendsto (fun t => doubleLog t / a) atTop atTop :=
    doubleLog_tendsto.atTop_div_const ha
  refine ⟨1 / (2*a), by positivity, ?_⟩
  filter_upwards [htend.eventually (eventually_ge_atTop 2),
    htend.eventually (eventually_ge_atTop ((B + n + 2)/β + 1)),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with t ht hn ht'
  let L := ⌊doubleLog t / a⌋₊
  have hL : 2 ≤ L := Nat.le_floor (by push_cast; exact ht)
  have hl : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hlo : (L : ℝ) ≤ doubleLog t / a := Nat.floor_le (by linarith)
  have hhi : doubleLog t / a < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmain := (le_div_iff₀ ha).mp hlo
  have hmain' : (L : ℝ) * B + 2 * L ≤ doubleLog t := by unfold a at hmain; linarith
  refine ⟨L,⟨hL,?_⟩,?_,?_⟩
  · have : doubleLog t ≤ Real.log t := Real.log_le_self ht'.le
    nlinarith
  · rw [one_div, inv_mul_le_iff₀ (by positivity)]
    have h := (div_lt_iff₀ ha).mp hhi
    nlinarith [show 2 ≤ (L : ℝ) by exact_mod_cast hL]
  intro q hq
  have hq' : (q : ℝ) ≤ L := by exact_mod_cast hq
  have hqlog : (q : ℝ) * Real.log B ≤ L * B :=
    mul_le_mul (by exact hq') (Real.log_le_self hp.le) (Real.log_nonneg hb) hl.le
  have hexp : exp (2 * L) * B ^ q ≤ Real.log t := by
    rw [← Real.exp_log hp, ← Real.exp_natCast_mul, ← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith : 2 * (L : ℝ) + q * Real.log B ≤ doubleLog t)).trans_eq
      (Real.exp_log ht')
  have hsize : B + n + 2 ≤ (L : ℝ) * β := (div_le_iff₀ hβ).mp (by linarith)
  have hdec : (B + n + 2) * L ≤ β * Real.log t / B ^ q := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : (L : ℝ)^2 ≤ exp (2 * L) := by
      nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * (L : ℝ) by positivity)]
    calc
      _ ≤ β * ((L : ℝ)^2 * B ^ q) := by
        nlinarith [mul_le_mul_of_nonneg_right hsize (show 0 ≤ (L : ℝ) * B ^ q by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hsq (by positivity)).trans hexp) hβ.le
  rw [le_div_iff₀ (by positivity), ← Real.log_le_log_iff (by positivity) one_pos,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_one, neg_mul, neg_div]
  push_cast
  nlinarith [Real.log_le_self hl.le]

/-- The geometric input after the chart and collar estimates in §15.7.
The polynomial loss in L is independent of the period. -/
def AlgebraicTubes (Ω : Set (V d)) (β : ℝ) : Prop :=
  ∃ (B A : ℝ) (n : ℕ), 1 ≤ B ∧ 0 < A ∧ ∀ᶠ t in atTop, ∀ L ∈ admissibleTimes t,
    TubeBound Ω L (t ^ (-β)) (A / L)
      (fun q => A * (B ^ q * (L : ℝ) ^ n * exp (-β * Real.log t / B ^ q)))

theorem algebraic_rate {β : ℝ} {R : ℝ → ℝ}
    (hΩ : Domain Ω) (hβ : 0 < β) (hg : AlgebraicTubes Ω β)
    (hr : InfimumBound d R (dynamicCost Ω β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, |R t| ≤ C * t ^ (d-1) / doubleLog t := by
  obtain ⟨K,hK,hk⟩ := dynamic_each hr
  obtain ⟨B,A,n,hB,hA,ha⟩ := hg
  obtain ⟨c,hc,hc'⟩ := algebraic_time hB hβ n
  refine ⟨K * (1 + 2*A) / c,by positivity,?_⟩
  filter_upwards [hk,ha,hc',eventually_gt_atTop 0,
    doubleLog_tendsto.eventually (eventually_gt_atTop 0)] with t ht he hl ht0 hd
  obtain ⟨L,hL,hsize,hq⟩ := hl
  have hp : 0 < (L : ℝ) := by exact_mod_cast (by have := hL.1; omega : 0 < L)
  have hint := (he L hL).integral hΩ
  have hsum : (∑ q ∈ Finset.Icc 1 L, A * (B ^ q * (L : ℝ) ^ n *
      exp (-β * Real.log t / B ^ q))) ≤ A / L := by
    calc
      _ ≤ ∑ _q ∈ Finset.Icc 1 L, A * (1 / (L : ℝ)^2) :=
        Finset.sum_le_sum fun q h => mul_le_mul_of_nonneg_left (hq q (Finset.mem_Icc.mp h).2) hA.le
      _ = _ := by
        rw [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
        field_simp
  have hs : normalized d R t ≤ K * (1 + 2 * A) / L := by
    apply (ht L hL).trans
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    unfold dynamicCost
    linarith [show (1+2*A)/(L : ℝ) = 1/L + A/L + A/L by ring]
  rw [mul_div_right_comm]
  apply (div_le_iff₀ (pow_pos ht0 (d-1))).mp
  apply hs.trans
  calc
    _ ≤ K * (1 + 2*A) / (c * doubleLog t) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsize
    _ = _ := by field_simp

end Weyl.Upgrade58
