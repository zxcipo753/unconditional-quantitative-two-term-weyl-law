module
public import TwoTermWeylLawLean.R7Polarization

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

def contrast (h : BasisFor Ω D σ S) (φ ψ : Func d) (c : Cut) (t : ℝ) (ξ : V d) :=
  density h (φ+ψ) c t ξ - density h (φ-ψ) c t ξ

def rieszDensity (h : BasisFor Ω D σ S) (φ : Func d) (c : Cut) (t : ℝ) (ξ : V d) :=
  ∑ j ∈ (finite_below h c t).toFinset, (t^2-S.μ j) * ‖locF (vec h j) φ ξ‖^2

theorem mode_identity (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (ξ : V d) (j : ℕ) :
    let F := fun g => locF (vec h j) g ξ
    let C := fun g => ‖F (φ+g)‖^2 - ‖F (φ-g)‖^2
    4 * ((rho ξ^2-S.μ j) * ‖F φ‖^2) =
      ∑ i, (C (second i φ) + slope i ξ * C (first i φ)) := by
  intro F C
  have he : ((↑(rho ξ ^ 2 - S.μ j) : ℂ)) * F φ =
        ∑ i : Fin d, (F (second i φ) + (slope i ξ : ℂ) * F (first i φ)) := by
    unfold F second
    simp_rw [first_F]
    unfold rho
    push_cast
    rw [mul_pow,sub_mul]
    exact sub_eq_iff_eq_add'.mpr (localized_equation hΩ (interior hΩ h j) hp hs ξ)
  have ha := congrArg (fun z => 4 * (z * conj (F φ)).re) he
  rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul,Complex.ofReal_re,
    Finset.sum_mul,Complex.re_sum,Finset.mul_sum] at ha
  rw [ha]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold C F
  rw [locF_pm hΩ hp (second_smooth hp i),locF_pm hΩ hp (first_smooth hp i),
    add_mul,Complex.add_re,mul_assoc,Complex.re_ofReal_mul]
  ring

theorem riesz_identity (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (c : Cut) (t : ℝ) (ξ : V d) :
    4 * (rieszDensity h φ c t ξ - (t^2-rho ξ^2) * density h φ c t ξ) =
      ∑ i, (contrast h φ (second i φ) c t ξ + slope i ξ * contrast h φ (first i φ) c t ξ) := by
  simp only [rieszDensity,contrast,density,power,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ (mode_identity hΩ h hp hs ξ j)
  ring

end Weyl.Packets
