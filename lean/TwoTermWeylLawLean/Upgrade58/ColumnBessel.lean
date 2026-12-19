module
public import TwoTermWeylLawLean.Upgrade58.CutEnergy
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


open Metric

theorem column_bessel (hΩ : Domain Ω) (hS : Realization Ω D T S)
    {w : V d → ℝ} (hw : Continuous w)
    (v : ℕ → graph Ω) (hv : ∀ i, ⇑(incl Ω (v i)) =ᵐ[dx Ω] (scaleField w (S.φ i)).f)
    (I : Finset ℕ) (ξ : V d) :
    ∑ i ∈ I, ‖transform Ω (incl Ω (v i)) ξ‖^2 ≤ ∫ x, w x^2 ∂dx Ω := by
  let p := fun x => (w x : ℂ)*phase ξ x
  have hp : MemLp p 2 (dx Ω) := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
    ((Complex.continuous_ofReal.comp hw).mul (phase_smooth ξ).continuous)
  have hn : ‖test Ω p‖^2 = ∫ x, w x^2 ∂dx Ω := by
    rw [test_norm hp]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [p,phase,sq_abs]
  rw [← hn]
  refine le_trans ?_ ((mode_orth hS).sum_inner_products_le (s := I) (test Ω p))
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  have he : transform Ω (incl Ω (v i)) ξ = ⟪test Ω p,modeVector hS i⟫ := by
    rw [transform_eq hΩ.2.2.1,test_eq hp]
    apply integral_congr_ae
    have ha : ⇑(modeVector hS i) =ᵐ[dx Ω] (S.φ i).f := (hS.1 i).1.choose.1.1.coeFn_toLp
    filter_upwards [hv i,ha] with x hx hx'
    rw [hx,hx']
    change (w x : ℂ) * _ * _ = _ * ((w x : ℂ) * _)
    ring
  rw [he,norm_inner_symm]

def unitVolume (d : ℕ) := volume.real (ball (0 : V d) 1)

theorem columns (hΩ : Domain Ω) (hS : Realization Ω D T S)
    {w : V d → ℝ} (hw : Continuous w)
    (v : ℕ → graph Ω) (hv : ∀ i, ⇑(incl Ω (v i)) =ᵐ[dx Ω] (scaleField w (S.φ i)).f)
    (I : Finset ℕ) {R : ℝ} (hr : 0 < R) :
    ∑ i ∈ I, ‖incl Ω (v i)‖^2 ≤
      R^d*unitVolume d*(∫ x, w x^2 ∂dx Ω) + (∑ i ∈ I, ‖v i‖^2)/R^2 := by
  have ho := hΩ.2.2.1
  have hb := hΩ.2.2.2.1
  refine (Finset.sum_le_sum (s := I) (fun i _ => split_norm ho hb (v i) hr)).trans ?_
  let B := closedBall (0 : V d) R
  have hi (i) (_ : i ∈ I) :
      Integrable (fun ξ => ‖transform Ω (incl Ω (v i)) ξ‖^2) (volume.restrict B) :=
    (transform_sq ho hb _).1.restrict
  rw [Finset.sum_add_distrib,← Finset.sum_div,← integral_finsetSum _ hi]
  refine add_le_add ?_ le_rfl
  have : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  refine (integral_mono (integrable_finsetSum _ hi)
    (integrable_const (∫ x, w x^2 ∂dx Ω)) (column_bessel hΩ hS hw v hv I)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,Measure.addHaar_real_closedBall volume _ hr.le]
  simp [V,unitVolume]

end Weyl.Upgrade58.NonlocalRobinTraceNorm

