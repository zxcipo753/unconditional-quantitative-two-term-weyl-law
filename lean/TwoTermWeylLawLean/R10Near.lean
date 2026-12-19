module
public import TwoTermWeylLawLean.R10Symbol
public import TwoTermWeylLawLean.R10Radial

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


theorem near (hΩ : Domain Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {D : Set (V d)} {S : Spectrum d} (h : BasisFor Ω D 0 S)
      (c : Cut) (r : ℝ), 1 ≤ r →
      (∫ ξ in ball (0 : V d) (2*radius r), |defect h 1 c r ξ|) ≤
        K*r^(d-1)*Real.log (1+r) := by
  obtain ⟨C,hC,hc⟩ := symbol_defect hΩ
  have hd : 0 < d := by have := hΩ.1; omega
  have ho : 0 ≤ omega d := by rw [← Windows.ball_unit hd]; exact measureReal_nonneg
  refine ⟨C*d*omega d*2^(d-1)*2,by positivity,?_⟩
  intro D S h c r hr
  have ht : 0 ≤ r := by linarith
  have hR : 0 ≤ radius r := by unfold radius; positivity
  have hh := (defect_energy hΩ h (φ:=1) contDiff_const c hr).1.abs
  have hi : IntegrableOn (fun ξ : V d => weight (radius r) ‖ξ‖)
      (ball 0 (2*radius r)) :=
    (((weight_cont (radius r)).comp continuous_norm).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine (integral_mono hh.restrict (hi.const_mul C) (fun ξ => ?_)).trans ?_
  · exact (hc h c r hr ξ).trans_eq (by simp [weight,div_eq_mul_inv])
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (log_ball hd hR) hC).trans ?_
  have hl : 0 ≤ Real.log (1+radius r) := Real.log_nonneg (by linarith)
  have hl' := Real.log_le_log (by positivity : 0 < 1+radius r)
    (add_le_add_right (radius_le hr) 1)
  have hpow := pow_le_pow_left₀ hR (radius_le hr) (d-1)
  rw [mul_pow]
  refine le_trans ?_ (le_of_eq (show C*(d*omega d*(2^(d-1)*r^(d-1)*(2*Real.log (1+r)))) =
    _ by ring))
  gcongr


end Weyl.Fringe
