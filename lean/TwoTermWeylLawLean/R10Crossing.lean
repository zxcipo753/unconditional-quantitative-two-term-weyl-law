module
public import TwoTermWeylLawLean.R10Packet
public import TwoTermWeylLawLean.R10Separation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


theorem crossing_mass (hΩ : Domain Ω) (h : BasisFor Ω D 0 S)
    (hp : ContDiff ℝ ∞ φ) (hz : ∀ y ∈ frontier Ω, φ y = 0)
    (ξ : V d) (I : Finset ℕ) {t : ℝ} (ht : 1 ≤ t)
    (he : ∀ j ∈ I, (S.μ j ≤ t^2 ∧ t ≤ rho ξ) ∨ (t^2 ≤ S.μ j ∧ rho ξ ≤ t)) :
    |rho ξ-t|^2 * power h φ ξ I ≤ 36 * ∑ i, mass Ω (partialAt i φ) := by
  let v := derivativeTest Ω φ ξ
  have hv := graph_estimate h v I
  rw [show ‖v‖^2 = _ from derivative_norm hΩ hp ξ] at hv
  have hw := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => power_le hΩ h (smooth_partial hp i) ξ I)
  unfold power at hw ⊢
  rw [Finset.sum_comm] at hw
  rw [Finset.mul_sum]
  refine le_trans (b:=18*((∑ j ∈ I, (‖⟪v,data h j⟫‖ / ‖data h j‖)^2) +
    ∑ j ∈ I, ∑ i, ‖locF (vec h j) (partialAt i φ) ξ‖^2)) ?_ (by linarith only [hv,hw])
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hr := rho_nonneg ξ
  have hb : 0 < ‖data h j‖ := by
    nlinarith [norm_nonneg (data h j),graph_mass h j,(Riesz.normalized h j).2]
  have h₁ := separate hr ht hb.le (graph_mass h j) (he j hj)
  have h₂ : |rho ξ-t| * rho ξ ≤ |S.μ j-rho ξ^2| := by
    rw [abs_sub_comm (S.μ j)]
    exact (mul_le_mul_of_nonneg_left (by linarith : rho ξ ≤ 1+rho ξ) (abs_nonneg _)).trans
      (crossing hr ht (he j hj))
  rw [← mul_pow,← Real.sq_sqrt (show 0 ≤ ∑ i, ‖locF (vec h j) (partialAt i φ) ξ‖^2 from
    Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine vector_gap (abs_nonneg _) hb hr (add_pos_of_pos_of_nonneg hb hr)
    (norm_nonneg _) (Real.sqrt_nonneg _) (norm_nonneg _) h₁ h₂ ?_ rfl
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,commutator hΩ h j hp hz,
    ← derivative_test hΩ h hp]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (directional ξ _))


end Weyl.Fringe
