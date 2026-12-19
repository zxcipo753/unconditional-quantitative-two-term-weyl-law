module
public import TwoTermWeylLawLean.R10Saturate
public import TwoTermWeylLawLean.R10Pairing
public import TwoTermWeylLawLean.R7CollarTests

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


open Windows
variable {w u v : V d → ℝ}

theorem wall_zero (hz : ∀ y ∈ frontier Ω, w y = 0) (U : Set (V d)) :
    (∫ y in U, w y ∂area Ω) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae (wall_ae Ω)] with y hy
  exact hz y hy

theorem test_zero (hz : ∀ y ∈ frontier Ω, w y = 0) :
    RealTests Ω D S w ↔ testError Ω S w =o[atTop] (fun t : ℝ => t^(d-1)) := by
  simp only [RealTests,twoTerms,wall_zero hz,sub_zero,mul_zero,zero_mul]
  rfl

theorem test_split (hΩ : Domain Ω) (h : BasisFor Ω D 0 S) (hw : Continuous w)
    (hu : Continuous u) (hv : Continuous v) (he : ∀ x ∈ Ω, w x = u x+v x) (t : ℝ) :
    testError Ω S w t = testError Ω S u t + testError Ω S v t := by
  rw [← (residual_error hΩ h hw t).2,← (residual_error hΩ h hu t).2,
    ← (residual_error hΩ h hv t).2,← integral_add (residual_error hΩ h hu t).1
      (residual_error hΩ h hv t).1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
  simp only [he x hx,add_mul]

theorem trace_zero (hΩ : Domain Ω) (hD : MeasurableSet D) (h : BasisFor Ω D 0 S)
    (hl : LocalBlocks Ω S) (hw : ContDiff ℝ ∞ w) (hz : ∀ y ∈ frontier Ω, w y = 0) :
    RealTests Ω D S w := by
  obtain ⟨B,hB,hb⟩ := split_zero hΩ hw hz
  apply (test_zero hz).mpr
  refine isLittleO_iff.mpr fun δ hδ => ?_
  obtain ⟨η,hη,he⟩ := error_small hΩ hD h hB hδ
  obtain ⟨u,v,hu,hs,hv,hz',ha,hm,hg⟩ := hb η hη
  have hz₁ : ∀ y ∈ frontier Ω, u y = 0 := by
    intro y hy
    exact image_eq_zero_of_notMem_tsupport (fun hx => hy.2 (hΩ.2.2.1.interior_eq.symm ▸ hs hx))
  have hf := (test_zero hz₁).mp (sharp_interior_test hΩ h hl hu hs)
  filter_upwards [he v hv hz' hm hg,hf.bound (half_pos hδ),eventually_gt_atTop (0:ℝ)]
    with t ht hi hp
  rw [test_split hΩ h hw.continuous hu.continuous hv.continuous ha]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < t^(d-1))] at hi ⊢
  exact (abs_add_le _ _).trans (by linarith only [hi,ht])

theorem trace_transfer (hΩ : Domain Ω) (hD : MeasurableSet D) (h : BasisFor Ω D 0 S)
    (hl : LocalBlocks Ω S) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (he : EqOn u v (frontier Ω)) (ha : RealTests Ω D S u) : RealTests Ω D S v := by
  have hz : ∀ y ∈ frontier Ω, (v-u) y = 0 := fun y hy => sub_eq_zero.mpr (he hy).symm
  simpa only [add_sub_cancel] using tests_add (v:=v-u) hΩ h hu (hv.sub hu) ha
    (trace_zero hΩ hD h hl (hv.sub hu) hz)


end Weyl.Fringe
