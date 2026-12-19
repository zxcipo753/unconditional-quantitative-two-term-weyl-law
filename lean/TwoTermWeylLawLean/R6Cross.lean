module
public import TwoTermWeylLawLean.R6Interior

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


variable {ψ : Func d}

theorem power_cross (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ ψ) (ξ : V d) (I : Finset ℕ) :
    |power h (φ+ψ) ξ I - power h (φ-ψ) ξ I| ≤ 4 * (√(power h φ ξ I) * √(mass Ω ψ)) := by
  have ha (v : Space Ω) {f g : Func d} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      locF v (f+g) ξ = locF v f ξ + locF v g ξ := by
    unfold locF
    rw [add_mul]
    exact act_add hΩ.2.2.1 hΩ.2.2.2.1 v (hf.mul (phase_smooth ξ)) (hg.mul (phase_smooth ξ))
  have hb (v : Space Ω) : locF v (φ-ψ) ξ = locF v φ ξ - locF v ψ ξ := by
    rw [sub_eq_add_neg,ha v (g:=-ψ) hp hq.neg]
    simp [locF,act,sub_eq_add_neg,integral_neg]
  have hc := Real.sum_mul_le_sqrt_mul_sqrt I (fun i => ‖locF (vec h i) φ ξ‖)
    (fun i => ‖locF (vec h i) ψ ξ‖)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (power_le hΩ h hq ξ I)) (Real.sqrt_nonneg _))) (by norm_num))
  unfold power
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [ha _ hp hq,hb,norm_add_sq_real,norm_sub_sq_real]
  have hm := abs_real_inner_le_norm (locF (vec h i) φ ξ) (locF (vec h i) ψ ξ)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hm).1],by linarith [(abs_le.mp hm).2]⟩

end Weyl.Packets
