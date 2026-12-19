module
public import TwoTermWeylLawLean.R6CrossTail

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

def slope (i : Fin d) (ξ : V d) : ℝ := -4 * Real.pi * ξ i

def first (i : Fin d) (φ : Func d) : Func d := Complex.I • partialAt i φ

def second (i : Fin d) (φ : Func d) : Func d := partialAt i (partialAt i φ)

theorem locF_pm (hΩ : Domain Ω) (hp : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ ψ)
    (u : Space Ω) (ξ : V d) :
    ‖locF u (φ+ψ) ξ‖^2 - ‖locF u (φ-ψ) ξ‖^2 =
      4 * (locF u ψ ξ * conj (locF u φ ξ)).re := by
  have ha {g : Func d} (hg : ContDiff ℝ ∞ g) :
      locF u (φ+g) ξ = locF u φ ξ + locF u g ξ := by
    unfold locF
    rw [add_mul]
    exact act_add hΩ.2.2.1 hΩ.2.2.2.1 u (hp.mul (phase_smooth ξ)) (hg.mul (phase_smooth ξ))
  have hb : locF u (φ-ψ) ξ = locF u φ ξ - locF u ψ ξ := by
    rw [sub_eq_add_neg,ha (g:=-ψ) hq.neg]
    simp [locF,act,sub_eq_add_neg,integral_neg]
  rw [ha hq,hb]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
  ring

theorem first_smooth (hp : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (first i φ) := (smooth_partial hp i).const_smul Complex.I

theorem second_smooth (hp : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (second i φ) := smooth_partial (smooth_partial hp i) i

theorem first_F (u : Space Ω) (ξ : V d) (i : Fin d) :
    (slope i ξ : ℂ) * locF u (first i φ) ξ =
      2 * symbol ξ i * locF u (partialAt i φ) ξ := by
  rw [first,locF,smul_mul_assoc,act_smul]
  unfold slope symbol locF
  push_cast
  ring

end Weyl.Packets
