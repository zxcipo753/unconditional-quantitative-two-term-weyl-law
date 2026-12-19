module

public import TwoTermWeylLawLean.Upgrade58.PathLoss

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal Topology

namespace Weyl.Upgrade58
open Impact

variable {d : ℕ} {Ω : Set (V d)} {G : MvPolynomial (Fin d) ℝ} {β : ℝ}

/-- The path volume inequality in §15.7 after restoring the omitted direction
coordinate. No first-impact constraint enters this inequality. -/
def PathVolume (Ω : Set (V d)) (G : MvPolynomial (Fin d) ℝ) (oriented : Bool) : Prop :=
  ∃ (B A : ℝ) (m : ℕ), 1 ≤ B ∧ 0 < A ∧ ∀ q : ℕ, 1 ≤ q →
    ∀ H ε : ℝ, (q:ℝ) ≤ H → 2 ≤ H → 0 < ε → ε ≤ 1 →
      (liouville Ω).real (pathBox G q H ε oriented) ≤
        A * (B ^ q * H ^ m * ε ^ ((B ^ q)⁻¹ : ℝ))

theorem small_gap (hb : 0 < β) : ∀ᶠ t in atTop, 0 < t^(-β) ∧ t^(-β) ≤ 1 ∧
    ∀ L ∈ admissibleTimes t, t^(-β) ≤ (L:ℝ)⁻¹ / 2 := by
  have ht := (isLittleO_log_rpow_atTop hb).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop 0,(tendsto_rpow_neg_atTop hb).eventually
    (gt_mem_nhds zero_lt_one),ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with t hp h₁ h₂
  have hx := Real.rpow_pos_of_pos hp (-β)
  refine ⟨hx,h₁.le, fun L hL => ?_⟩
  have hl : 0 < (L:ℝ) := by exact_mod_cast (by have := hL.1; omega : 0 < L)
  change Real.log t / t ^ β < 1/2 at h₂
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← mul_le_mul_iff_right₀ hl,
    mul_inv_cancel₀ hl.ne', ← mul_assoc]
  rw [div_eq_mul_inv,← Real.rpow_neg hp.le] at h₂
  linarith [mul_le_mul_of_nonneg_right hL.2 hx.le]

theorem estimates_of_volume (hΩ : Domain Ω)
    (hw : ∀ y ∈ frontier Ω, wallValue G y = 0) (hb : 0 < β)
    (hv : PathVolume Ω G true) {k : ℕ} {W : ℝ} (hw' : 0 ≤ W)
    (he : ∀ᶠ L : ℕ in atTop,
      (liouville Ω).real (weakHits Ω G L ((L:ℝ)^k)⁻¹) ≤ W / L) :
    PathEstimates Ω G β := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨B,A,m,hB,hA,hvol⟩ := hv
  obtain ⟨C,hC,hcol⟩ := largeCollar_loss hΩ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and (hcol.and (path_geometry hΩ hw k)))
  let K := A + (C+W) + (liouville Ω).real univ * N
  have hu := measureReal_nonneg (μ := liouville Ω) (s := univ)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨B,K,k+2,(k+2)*m,hB,hK,?_⟩
  filter_upwards [small_gap hb] with t ht
  intro L hL
  have h₂ : (2:ℝ) ≤ L := by exact_mod_cast hL.1
  have hl : 0 < (L:ℝ) := by linarith
  have hH : (L:ℝ) ≤ (L:ℝ)^(k+2) := le_self_pow₀ (by linarith) (by omega)
  have hbox (q : ℕ) (hq : q ∈ Icc 1 L) :
      (liouville Ω).real (pathBox G q ((L:ℝ)^(k+2)) (t^(-β)) true) ≤
        K * (B^q * (L:ℝ)^((k+2)*m) * (t^(-β))^((B^q)⁻¹ : ℝ)) := by
    have hb' : 0 < B := by linarith
    have hp := ht.1
    rw [pow_mul]
    refine (hvol q hq.1 _ _ ((Nat.cast_le.mpr hq.2).trans hH) (h₂.trans hH)
      ht.1 ht.2.1).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    unfold K
    exact (le_add_of_nonneg_right (add_nonneg hC.le hw')).trans
      (le_add_of_nonneg_right (by positivity))
  by_cases h : N ≤ L
  · obtain ⟨hh,hc,hg⟩ := hN L h
    refine ⟨largeCollar Ω L ∪ weakHits Ω G L ((L:ℝ)^k)⁻¹,?_,
      fun q hq => ⟨hbox q hq, fun z hz o ho s _ hs hi he' => ?_⟩⟩
    · refine (measureReal_union_le _ _).trans ((add_le_add hc hh).trans ?_)
      rw [← add_div]
      unfold K
      exact div_le_div_of_nonneg_right ((le_add_of_nonneg_left hA.le).trans
        (le_add_of_nonneg_right (by positivity))) hl.le
    apply hg q hq.1 z hz o ho s hs hi
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (he'.trans (ht.2.2 L hL))
  refine ⟨univ,?_,fun q hq => ⟨hbox q hq,fun _ hz => (hz (mem_univ _)).elim⟩⟩
  rw [le_div_iff₀ hl]
  unfold K
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge h)) hu).trans
    (le_add_of_nonneg_left (by positivity))

theorem regular_estimates (hΩ : Domain Ω)
    (hw : ∀ y ∈ frontier Ω, wallValue G y = 0)
    (hreg : ∀ y ∈ frontier Ω, gradient (wallValue G) y ≠ 0)
    (hb : 0 < β) (hv : PathVolume Ω G true) : PathEstimates Ω G β := by
  apply estimates_of_volume (k := 1) hΩ hw hb hv (le_refl 0)
  filter_upwards [weakHits_vanish hΩ hreg] with L h
  simp [h]

end Weyl.Upgrade58
