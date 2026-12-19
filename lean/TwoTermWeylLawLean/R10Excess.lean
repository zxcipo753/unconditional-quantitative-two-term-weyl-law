module
public import TwoTermWeylLawLean.R9PhaseEnergy

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


open Riesz
variable {w : V d → ℝ} {r : ℝ}

def outside (d : ℕ) (r : ℝ) := (ball (0 : V d) (2*radius r))ᶜ

theorem exterior {ξ : V d} (hξ : ξ ∈ outside d r) : 2*r ≤ rho ξ := by
  rw [outside,mem_compl_iff,mem_ball_zero_iff,not_lt] at hξ
  unfold rho
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hξ (by positivity : 0 ≤ 2*Real.pi))
  rw [mul_left_comm,radius_eq]

theorem saved_energy (hΩ : Domain Ω) (h : BasisFor Ω D 0 S)
    (hw : ContDiff ℝ ∞ w) (v : ℕ → graph Ω)
    (hv : ∀ i, ⇑(incl Ω (v i)) =ᵐ[dx Ω] (scaleField w (S.φ i)).f)
    (hr : 1 ≤ r) :
    let I := (finite_below h .closed r).toFinset
    (∑ i ∈ I, ((r^2+1)*‖incl Ω (v i)‖^2-‖v i‖^2)) +
        r^2*(∫ ξ in outside d r, Packets.density h (realCut w) .closed r ξ) ≤
      bulk d (∫ x, w x^2 ∂dx Ω) r := by
  intro I
  let F := Packets.density h (realCut w) .closed r
  let m := ∫ x, w x^2 ∂dx Ω
  have hf : ContDiff ℝ ∞ (realCut w) := Complex.ofRealCLM.contDiff.comp hw
  have hi : Integrable F := (density_energy hΩ h hf .closed r).1
  have ha (i ξ) : transform Ω (incl Ω (v i)) ξ = locF (vec h i) (realCut w) ξ := by
    rw [transform_eq hΩ.2.2.1,locF,act]
    apply integral_congr_ae
    filter_upwards [hv i,vec_ae h i] with x hx hx'
    rw [hx,hx']
    change (w x:ℂ)*_ * _ = _ * ((w x:ℂ)*_)
    ring
  have hb (ξ) : (∑ i ∈ I, (r^2-rho ξ^2)*‖transform Ω (incl Ω (v i)) ξ‖^2) =
      (r^2-rho ξ^2)*F ξ := by
    simp_rw [ha,← Finset.mul_sum]; rfl
  have hj (i) (_ : i ∈ I) := (graph_symbol hΩ (v i) r).1
  have hk := integrable_finsetSum I hj
  simp_rw [hb] at hk
  have hl := hi.indicator (show MeasurableSet (outside d r) from measurableSet_ball.compl)
  obtain ⟨hu,hf'⟩ := riesz_flat (d:=d) (lt_of_lt_of_le (by decide) hΩ.1) m hr
  unfold Riesz.bulk
  rw [← hf',← integral_indicator (show MeasurableSet (outside d r) from measurableSet_ball.compl)]
  simp_rw [← (graph_symbol hΩ _ r).2]
  rw [← integral_finsetSum I hj,← integral_const_mul]
  simp_rw [hb]
  rw [← integral_add hk (hl.const_mul _)]
  refine integral_mono (hk.add (hl.const_mul _)) hu ?_
  intro ξ
  change (r^2-rho ξ^2)*F ξ + r^2*(outside d r).indicator F ξ ≤ (r^2-rho ξ^2)*flat d m r ξ
  have hp : 0 ≤ F ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ r := by linarith
  by_cases hh : ξ ∈ ball (0 : V d) (radius r)
  · have ho : ξ ∉ outside d r := notMem_compl_iff.mpr
      (ball_subset_ball (by have : 0 ≤ radius r := by unfold radius; positivity
                            linarith) hh)
    rw [indicator_of_notMem ho,mul_zero,add_zero,flat,indicator_of_mem hh]
    rw [mem_ball_zero_iff] at hh
    have he : rho ξ ≤ r := by
      simpa only [rho,radius_eq] using mul_le_mul_of_nonneg_left hh.le
        (by positivity : 0 ≤ 2*Real.pi)
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (pow_le_pow_left₀ (rho_nonneg ξ) he 2))
    exact (power_le hΩ h hf ξ I).trans_eq (by simp [realCut,mass,m,sq_abs])
  rw [flat,indicator_of_notMem hh,mul_zero]
  by_cases ho : ξ ∈ outside d r
  · rw [indicator_of_mem ho,← add_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [exterior ho]) hp
  rw [indicator_of_notMem ho,mul_zero,add_zero]
  rw [mem_ball_zero_iff,not_lt] at hh
  have he : r ≤ rho ξ := by
    simpa only [rho,radius_eq] using mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ 2*Real.pi)
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hp


end Weyl.Fringe
