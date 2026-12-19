module
public import TwoTermWeylLawLean.R9Charge

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {T : Operator Ω} {S : Spectrum d}
  {w k : V d → ℝ} {r : ℝ}

theorem trial_bound (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hS : Realization Ω D (constantOp Ω 0) S)
    {f : Func d} (hf : ContDiff ℝ ∞ f) (hz : ∀ y ∈ frontier Ω, f y = 0) (r : ℝ) :
    r^2*mass Ω f - ∑ i, mass Ω (partialAt i f) ≤
      ∑ i ∈ lowSet hS .closed r, (r^2-S.μ i)*‖act (vec ((constantOp_iff hD 0).mp hS) i) f‖^2 := by
  let K := Complex.conjCLE.toContinuousLinearMap
  have he : Essential Ω D (smoothField (K ∘ f)) := by
    exact ⟨(smooth_essential hΩ.2.2.1 hΩ.2.2.2.1 (Impact.wall_null hΩ)
      (K.contDiff.comp hf) (fun y hy => by simp [hz y hy])).1,Eventually.of_forall fun _ => rfl⟩
  obtain ⟨G,hg⟩ := bounded_trace hΩ
  obtain ⟨c,B,hb,hB,hc⟩ := mixed_form hΩ hg D _ (constantOp_symm Ω 0)
  let v := insertField hΩ hg he
  let J := entry G D
  have hp (x) : 0 ≤ ⟪x,B x⟫.re := by linarith [hc x,sq_nonneg ‖x‖]
  have hh := majorant (I:=lowSet hS .closed r) (E:=r^2) (hS.decomposition hΩ hg hb)
    hp hB (fun i hi => (hS.finite .closed r).mem_toFinset.mpr hi.le) v
  have hm : ‖J v‖^2 = mass Ω f := by
    rw [Clamped.mass_eq (show ⇑(J v) =ᵐ[dx Ω] K ∘ f from he.1.1.coeFn_toLp)]
    simp [mass,K]
  have hv : ‖v‖^2 = mass Ω f + ∑ i, mass Ω (partialAt i f) := by
    change ‖v.val‖^2 = _
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option]
    refine congrArg₂ (· + ·) hm (Finset.sum_congr rfl fun i _ => ?_)
    rw [Clamped.mass_eq (show ⇑(v.val (some i)) =ᵐ[dx Ω] (smoothField (K ∘ f)).g i from
      (he.1.2.2 i).1.coeFn_toLp)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change ‖fderiv ℝ (K ∘ f) x (axis i)‖^2 = _
    rw [fderiv_comp x K.differentiableAt (hf.differentiable (by simp) x),K.fderiv]
    change ‖conj (partialAt i f x)‖^2 = _
    rw [Complex.norm_conj]
  refine le_trans ?_ (le_trans hh ?_)
  · rw [hb,show constantOp Ω 0 (wallMap G D v) = 0 by simp [constantOp],
      inner_zero_right,add_zero,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
    change _ ≤ (r^2+c)*‖J v‖^2 - ((‖v‖:ℂ)^2 + ((c-1:ℝ):ℂ) * (‖J v‖:ℂ)^2).re
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,hm,hv,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re]
    exact le_of_eq (by ring)
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  rw [norm_inner_symm,inner_pair]
  have hv' : ⇑(J v) =ᵐ[dx Ω] K ∘ f := he.1.1.coeFn_toLp
  have ht (u : Space Ω) : pair Ω u (J v) = act u f := by
    rw [pair_congr (EventuallyEq.rfl : ⇑u =ᵐ[dx Ω] ⇑u) hv']
    simp [pair,K,act]
  rw [ht]
  rfl

end Weyl.Riesz
