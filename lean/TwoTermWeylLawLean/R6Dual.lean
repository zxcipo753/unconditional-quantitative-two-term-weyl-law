module
public import TwoTermWeylLawLean.R6CrossTail

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


theorem dual (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Func d, ContDiff ℝ ∞ ψ →
      ∀ (c : Cut) (t : ℝ), 1 ≤ t →
        |∫ ξ, defect h (φ+ψ) c t ξ - defect h (φ-ψ) c t ξ| ≤
          4 * √(mass Ω ψ) * (B*t^(d-1)) := by
  obtain ⟨C,hC,hc⟩ := defect_cross hΩ h hp hs
  refine ⟨C * |shellConstant d|,by positivity,fun ψ hq c t ht => ?_⟩
  have hd : 0 < d := lt_of_lt_of_le (by decide) hΩ.1
  have hi (f : Func d) (hf : ContDiff ℝ ∞ f) : Integrable (defect h f c t) :=
    (density_energy hΩ h hf c t).1.sub (flat_integral hd _ ht).1
  obtain ⟨hk,ha⟩ := radial hd (radius_le ht) ht
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((hi (φ+ψ) (hp.add hq)).sub (hi (φ-ψ) (hp.sub hq))).abs (hk.const_mul _) (hc ψ hq c t ht)).trans ?_)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4 * (C * √(mass Ω ψ)))).trans ?_
  rw [show 4 * (C * √(mass Ω ψ)) * (shellConstant d * t^(d-1)) =
    4 * √(mass Ω ψ) * (C * shellConstant d * t^(d-1)) by ring]
  gcongr
  exact le_abs_self _

end Weyl.Packets
