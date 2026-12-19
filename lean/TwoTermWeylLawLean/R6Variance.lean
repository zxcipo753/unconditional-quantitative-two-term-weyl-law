module
public import TwoTermWeylLawLean.R6Dual
public import TwoTermWeylLawLean.R6Localized

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


/-- The whole spatial error, in local L² at the sharp shell scale.
The cutoff is fixed but the test function in duality may depend on t. -/
theorem local_L2 (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    {w : V d → ℝ} (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : Cut) (t : ℝ), 1 ≤ t →
      √(∫ x, (w x * residual S c t x)^2 ∂dx Ω) ≤ B*t^(d-1) := by
  let u : Func d := fun x => w x
  have hu : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp hw
  obtain ⟨B,hB,hb⟩ := dual hΩ h hu ((tsupport_comp_subset (g:=Complex.ofReal) rfl w).trans hs)
  refine ⟨B,hB,fun c t ht => ?_⟩
  let v : Func d := fun x => ↑(w x * residual S c t x)
  have hv : ContDiff ℝ ∞ v := Complex.ofRealCLM.contDiff.comp (localized hΩ h hw hs c t)
  obtain ⟨ha,hj,he⟩ := defect_energy (φ:=u+v) hΩ h (hu.add hv) c ht
  obtain ⟨ha',hj',he'⟩ := defect_energy (φ:=u-v) hΩ h (hu.sub hv) c ht
  have hz := hb v hv c t ht
  have eq (x) : ‖(u+v) x‖^2 * residual S c t x - ‖(u-v) x‖^2 * residual S c t x =
      4 * (w x * residual S c t x)^2 := by
    simp only [u,v,Pi.add_apply,Pi.sub_apply,← Complex.ofReal_add,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  rw [integral_sub ha ha',he,he',← integral_sub hj hj'] at hz
  simp only [eq,integral_const_mul,mass,v,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hz
  let M := ∫ x, (w x * residual S c t x)^2 ∂dx Ω
  have hm : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  change |4*M| ≤ 4 * √M * (B*t^(d-1)) at hz
  change √M ≤ B*t^(d-1)
  rcases hm.eq_or_lt with hm' | hm'
  · rw [← hm',Real.sqrt_zero]; positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4 * √M)
  rw [mul_assoc,Real.mul_self_sqrt hm]
  exact (le_abs_self _).trans hz

end Weyl.Packets
