module
public import TwoTermWeylLawLean.R6Elastic

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


variable {w : V d → ℝ} {p q : ℝ}

theorem buckling_tail (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : 0 < p) (hpq : p < q) (hq : q ≤ 1)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop,
      let L := (finite_below h .closed (p*t)).toFinset
      ∀ z : Coefs L, ‖z‖ = 1 →
        energy Ω 2 (trial S L w z) ≤ (q*t)^2 * energy Ω 1 (trial S L w z) + B := by
  have hd : 0 < d := lt_of_lt_of_le (by decide) hΩ.1
  obtain ⟨C,hC,hc⟩ := far_decay hΩ h 2 hp hpq hq (Complex.ofRealCLM.contDiff.comp hw)
    ((tsupport_comp_subset (g:=Complex.ofReal) rfl w).trans hs)
  refine ⟨C*shellConstant d,?_⟩
  filter_upwards [hc,eventually_ge_atTop (1:ℝ),
    (tendsto_id.const_mul_atTop hp).eventually (eventually_ge_atTop 1)] with t he ht ht'
  change 1 ≤ p*t at ht'
  have hq0 := hp.trans hpq
  intro L z hz
  let f := trial S L w z
  have hf := clamped_trial hΩ h z hw hs 2
  obtain ⟨ha,ha'⟩ := Clamped.moment hΩ hf
  obtain ⟨hb,hb'⟩ := Clamped.moment hΩ (Clamped.first hf (by decide))
  have hh : radius (p*t) ≤ t := (radius_le ht').trans
    (mul_le_of_le_one_left (by linarith) (hpq.le.trans hq))
  obtain ⟨hi,hu⟩ := radial hd hh ht
  have ht0 : 0 < t := by linarith
  rw [← sub_le_iff_le_add',← ha',← hb',← integral_const_mul,
    ← integral_sub ha (hb.const_mul _)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < t^(d-1))
  rw [← integral_const_mul]
  refine (integral_mono ((ha.sub (hb.const_mul _)).const_mul _) (hi.const_mul C) ?_).trans ?_
  · intro ξ
    simp only [Pi.sub_apply]
    rw [frequency_eq,pow_one,← pow_mul]
    rcases le_total (rho ξ) (q*t) with hl|hl
    · have hle : rho ξ ^ (2*2) * ‖transform Ω f ξ‖^2 ≤
          (q*t)^2 * (rho ξ^2 * ‖transform Ω f ξ‖^2) := by
        rw [pow_mul,sq (rho ξ^2),mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rho_nonneg ξ) hl 2) (by positivity)
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)).trans
        (by unfold kernel; positivity)
    refine le_trans ?_ (he ξ hl)
    refine mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (blend_estimate hΩ h z hz hw ξ)
      (pow_nonneg (rho_nonneg _) _)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hu hC).trans_eq (by ring)

end Weyl.Packets
