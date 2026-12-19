module
public import TwoTermWeylLawLean.R6Trial
public import TwoTermWeylLawLean.R6Far

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

variable {w : V d → ℝ} {p q : ℝ} {m : ℕ}

theorem frequency_eq (ξ : V d) : Clamped.frequency ξ = rho ξ ^ 2 := by
  have ht : ∑ i, ‖ξ i‖^2 = ‖ξ‖^2 := (EuclideanSpace.norm_sq_eq ξ).symm
  simp only [Clamped.frequency,symbol,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,Complex.norm_I,mul_one,mul_pow,← Finset.mul_sum,ht,rho]

theorem energy_tail (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (m : ℕ)
    (hp : 0 < p) (hpq : p < q) (hq : q ≤ 1)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop,
      let L := (finite_below h .closed (p*t)).toFinset
      ∀ z : Coefs L, ‖z‖ = 1 →
        energy Ω m (trial S L w z) ≤ (q*t)^(2*m) * mass Ω (trial S L w z) + B := by
  have hd : 0 < d := lt_of_lt_of_le (by decide) hΩ.1
  obtain ⟨C,hC,hc⟩ := far_decay hΩ h m hp hpq hq (Complex.ofRealCLM.contDiff.comp hw)
    ((tsupport_comp_subset (g:=Complex.ofReal) rfl w).trans hs)
  refine ⟨C*shellConstant d,?_⟩
  filter_upwards [hc,eventually_ge_atTop (1:ℝ),
    (tendsto_id.const_mul_atTop hp).eventually (eventually_ge_atTop 1)] with t he ht ht'
  change 1 ≤ p*t at ht'
  have hq0 := hp.trans hpq
  intro L z hz
  let f := trial S L w z
  have hf := clamped_trial hΩ h z hw hs m
  obtain ⟨ha,ha'⟩ := Clamped.moment hΩ hf
  obtain ⟨hb,hb'⟩ := Clamped.plancherel hΩ
    (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hf.1.continuous)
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
    rw [frequency_eq,← pow_mul]
    rcases le_total (rho ξ) (q*t) with hl|hl
    · have hle := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rho_nonneg ξ) hl (2*m))
        (sq_nonneg ‖transform Ω f ξ‖)
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)).trans
        (by unfold kernel; positivity)
    refine le_trans ?_ (he ξ hl)
    refine mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (blend_estimate hΩ h z hz hw ξ)
      (pow_nonneg (rho_nonneg _) _)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hu hC).trans_eq (by ring)

end Weyl.Packets
