module
public import TwoTermWeylLawLean.R10Excess
public import TwoTermWeylLawLean.R10Window
public import TwoTermWeylLawLean.R9Surface

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {T : Operator Ω} {S : Spectrum d}
  {w k : V d → ℝ} {r : ℝ}

variable {L : ℝ}
open Fringe

theorem energy_outside (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hS : Realization Ω D (constantOp Ω 0) S) (hr : 1 ≤ r)
    (hk : Continuous k) (hw : Screen Ω k w r L) :
    total hS r + r^2*(∫ ξ in outside d r, Packets.density ((constantOp_iff hD 0).mp hS) (realCut w) .closed r ξ) ≤ bulk d (vol Ω) r +
      (4+d*L^2)*r^2*(∑ i ∈ lowSet hS .closed r, mass Ω (scaleField k (S.φ i)).f) := by
  have hs := (constantOp_iff hD 0).mp hS
  have hg (i) : Essential Ω (frontier Ω) (scaleField w (S.φ i)) := by
    refine ⟨(scaled hΩ hw.smooth (hs.1 i).1).1,?_⟩
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
    simp [scaleField,hw.zero y hy]
  let v := fun i => liftField hΩ.2.2.1 hΩ.2.2.2.1 (hg i)
  have hv (i) : ⇑(incl Ω (v i)) =ᵐ[dx Ω] (scaleField w (S.φ i)).f :=
    incl_lift _ _ (hg i)
  let I := lowSet hS .closed r
  have hcol := saved_energy hΩ hs hw.smooth v hv hr
  have hvol : bulk d (∫ x, w x^2 ∂dx Ω) r ≤ bulk d (vol Ω) r := by
    have ha := coefficient_pos d
    have hr' : 0 ≤ r := by linarith
    unfold bulk
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (charge_one hΩ hk hw).1
      (by positivity)) (by positivity)
  refine le_trans ?_ (add_le_add_left (hcol.trans hvol) _)
  rw [add_right_comm _ _ ((4+_)*_*_)]
  apply add_le_add_left
  rw [show (finite_below hs .closed r).toFinset = lowSet hS .closed r from rfl,total,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Clamped.mass_eq (hv i)]
  have he : ‖v i‖^2 = _ := localized_energy hΩ hw.smooth (hs.1 i)
  rw [he]
  let m := fun b => mass Ω (scaleField b (S.φ i)).f
  obtain ⟨_,h₁,h₂⟩ := charge hΩ hk hw (hs.1 i).1.1.1
  obtain ⟨hn,hp⟩ := normalized hs i
  change mass Ω (S.φ i).f - m w ≤ 4*m k at h₁
  rw [hn] at h₁
  have hh := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (in_low hS .closed r hi))
  have hz : 0 ≤ m k := integral_nonneg fun _ => sq_nonneg _
  change _ ≤ (r^2+1)*m w - ((S.μ i+1)*m w + _) + _ * m k
  change _ ≤ d*(L*r)^2*m k at h₂
  linarith only [hh,h₂,mul_nonneg hp hz]

end Weyl.Riesz
