module
public import TwoTermWeylLawLean.R7RieszSymbol

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

theorem mode_cross (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (hq : ContDiff ℝ ∞ ψ) (ξ : V d) (j : ℕ) :
    let F := fun g => locF (vec h j) g ξ
    let C := fun g => ‖F (ψ+g)‖^2 - ‖F (ψ-g)‖^2
    (rho ξ^2-S.μ j) * C φ =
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
  have ha := congrArg (fun z => 4 * (z * conj (F ψ)).re) he
  rw [mul_assoc,Complex.re_ofReal_mul,
    Finset.sum_mul,Complex.re_sum,Finset.mul_sum] at ha
  unfold C
  rw [locF_pm hΩ hq hp,mul_left_comm,ha]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold F
  rw [locF_pm hΩ hq (second_smooth hp i),locF_pm hΩ hq (first_smooth hp i),
    add_mul,Complex.add_re,mul_assoc,Complex.re_ofReal_mul]
  ring

theorem packet_cross_identity (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (hq : ContDiff ℝ ∞ ψ)
    (c : Cut) (t : ℝ) (ξ : V d) :
    rieszDensity h (ψ+φ) c t ξ - rieszDensity h (ψ-φ) c t ξ -
      (t^2-rho ξ^2)*contrast h ψ φ c t ξ =
      ∑ i, (contrast h ψ (second i φ) c t ξ + slope i ξ * contrast h ψ (first i φ) c t ξ) := by
  simp only [rieszDensity,contrast,density,power,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ (mode_cross hΩ h hp hs hq ξ j)
  ring

end Weyl.Packets
