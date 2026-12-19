module
public import TwoTermWeylLawLean.R7MeanResidual
public import TwoTermWeylLawLean.R7DualCancellation

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

theorem mean_duality (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (hp : ContDiff ℝ ∞ φ)
    (c : Cut) {t : ℝ} (ht : 1 ≤ t) :
    Integrable (meanDefect h φ c t) ∧
    Integrable (fun x => ‖φ x‖^2 * meanError h c t x) (dx Ω) ∧
    (∫ ξ, meanDefect h φ c t ξ) = ∫ x, ‖φ x‖^2 * meanError h c t x ∂dx Ω := by
  obtain ⟨hi,he⟩ := mean_energy hΩ h hp c t
  obtain ⟨hj,hf⟩ := riesz_flat (d:=d) (lt_of_lt_of_le (by decide) hΩ.1) (mass Ω φ) ht
  obtain ⟨hk,ha⟩ := error_weight hΩ h hp c t
  refine ⟨hi.sub hj,hk,?_⟩
  unfold meanDefect
  rw [ha,integral_sub hi hj,he,hf,mainMean]
  ring

theorem mean_L2 (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    {w : V d → ℝ} (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : Cut) (t : ℝ), 1 ≤ t →
      √(∫ x, (w x * meanError h c t x)^2 ∂dx Ω) ≤ B*t^d := by
  let u : Func d := fun x => w x
  have hu : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp hw
  obtain ⟨B,hB,hb⟩ := dual_cancellation hΩ h hu
    ((tsupport_comp_subset (g:=Complex.ofReal) rfl w).trans hs)
  refine ⟨B/4,by positivity,fun c t ht => ?_⟩
  let v : Func d := fun x => ↑(w x * meanError h c t x)
  have hv : ContDiff ℝ ∞ v := Complex.ofRealCLM.contDiff.comp (error_smooth hΩ h hw hs c t)
  obtain ⟨ha,hj,he⟩ := mean_duality (φ:=v+u) hΩ h (hv.add hu) c ht
  obtain ⟨ha',hj',he'⟩ := mean_duality (φ:=v-u) hΩ h (hv.sub hu) c ht
  have hz := (hb v hv c t ht).2
  have eq (x) : ‖(v+u) x‖^2 * meanError h c t x - ‖(v-u) x‖^2 * meanError h c t x =
      4 * (w x * meanError h c t x)^2 := by
    simp only [u,v,Pi.add_apply,Pi.sub_apply,← Complex.ofReal_add,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  rw [integral_sub ha ha',he,he',← integral_sub hj hj'] at hz
  simp only [eq,integral_const_mul,mass,v,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hz
  let M := ∫ x, (w x * meanError h c t x)^2 ∂dx Ω
  have hm : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  change |4*M| ≤ B*t^d*√M at hz
  change √M ≤ B/4*t^d
  rcases hm.eq_or_lt with hm' | hm'
  · rw [← hm',Real.sqrt_zero]; positivity
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hm')
  rw [Real.mul_self_sqrt hm]
  linarith only [(le_abs_self _).trans hz]

end Weyl.Packets
