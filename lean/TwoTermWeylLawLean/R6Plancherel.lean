module
public import TwoTermWeylLawLean.R6Symbol

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

theorem packet_energy (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (hp : ContDiff ℝ ∞ φ) (j : ℕ) :
    Integrable (fun ξ => ‖locF (vec h j) φ ξ‖^2) ∧
    Integrable (fun x => ‖φ x‖^2 * ‖(S.φ j).f x‖^2) (dx Ω) ∧
    (∫ ξ, ‖locF (vec h j) φ ξ‖^2) = ∫ x, ‖φ x‖^2 * ‖(S.φ j).f x‖^2 ∂dx Ω := by
  obtain ⟨M,hM⟩ := mul_op hΩ hp.continuous
  let v := M (vec h j)
  have hf : locF (vec h j) φ = transform Ω v := by
    funext ξ
    rw [transform_eq hΩ.2.2.1]
    apply integral_congr_ae
    filter_upwards [hM (vec h j)] with x hx
    change vec h j x * (φ x * phase ξ x) = M (vec h j) x * phase ξ x
    rw [hx,Pi.mul_apply]
    ring
  have he : (fun x => ‖v x‖^2) =ᵐ[dx Ω] fun x => ‖φ x‖^2 * ‖(S.φ j).f x‖^2 := by
    filter_upwards [hM (vec h j),vec_ae h j] with x hx hy
    simp only [v,hx,Pi.mul_apply,hy,norm_mul,mul_pow]
  obtain ⟨ha,hb⟩ := transform_sq hΩ.2.2.1 hΩ.2.2.2.1 v
  rw [hf]
  exact ⟨ha,(Lp.memLp v).norm.integrable_sq.congr he,
    hb.trans ((L2_sq v).symm.trans (integral_congr_ae he))⟩

theorem density_energy (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (hp : ContDiff ℝ ∞ φ)
    (c : Cut) (t : ℝ) :
    Integrable (density h φ c t) ∧
    (∫ ξ, density h φ c t ξ) = ∫ x, ‖φ x‖^2 * diagonal S c t x ∂dx Ω := by
  have hh := packet_energy hΩ h hp
  refine ⟨integrable_finsetSum _ (fun j _ => (hh j).1),?_⟩
  simp only [density,power,diagonal_finite c t _ (finite_below h c t),Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => (hh j).1),integral_finsetSum _ (fun j _ => (hh j).2.1)]
  exact Finset.sum_congr rfl fun j _ => (hh j).2.2

end Weyl.Packets
