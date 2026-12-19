module
public import TwoTermWeylLawLean.R5ClampCoeff

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

def rho (ξ : V d) := 2 * Real.pi * ‖ξ‖

theorem rho_nonneg (ξ : V d) : 0 ≤ rho ξ := by unfold rho; positivity

theorem gap_step (hΩ : Domain Ω) {u : Space Ω} {μ : ℝ}
    (hu : InteriorEquation Ω μ u) (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω)
    (ξ : V d) {w : ℝ} (he : w * (1 + rho ξ) ≤ |rho ξ ^ 2 - μ|) :
    let F := fun g => ‖locF u g ξ‖
    w * F φ ≤ ∑ i : Fin d, (F (partialAt i (partialAt i φ)) + 2 * F (partialAt i φ)) := by
  intro F
  have hr := rho_nonneg ξ
  have ha : ((↑(rho ξ ^ 2 - μ) : ℂ)) * locF u φ ξ =
        ∑ i : Fin d, (locF u (partialAt i (partialAt i φ)) ξ +
          2 * symbol ξ i * locF u (partialAt i φ) ξ) := by
    unfold rho
    push_cast
    rw [mul_pow,sub_mul]
    exact sub_eq_iff_eq_add'.mpr (localized_equation hΩ hu hp hs ξ)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + rho ξ)
  rw [← mul_assoc,mul_comm _ w]
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,ha,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans ?_)
  rw [norm_mul,mul_add,← mul_assoc]
  refine add_le_add (le_mul_of_one_le_left (norm_nonneg _) (by linarith)) ?_
  exact mul_le_mul_of_nonneg_right ((symbol_le ξ i).trans (by unfold rho; linarith)) (norm_nonneg _)

theorem square_sum (x y : Fin d → ℝ) :
    (∑ i, (x i + 2*y i))^2 ≤ (d:ℝ) * ∑ i, (2*(x i)^2 + 8*(y i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1:ℝ))
    (fun i => x i + 2*y i)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity))
  nlinarith [sq_nonneg (x i - 2*y i)]

theorem crossing {r t μ : ℝ} (hr : 0 ≤ r) (ht : 1 ≤ t)
    (he : (μ ≤ t^2 ∧ t ≤ r) ∨ (t^2 ≤ μ ∧ r ≤ t)) :
    |r-t| * (1+r) ≤ |r^2 - μ| := by
  calc
    _ ≤ |r-t| * (r+t) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |r^2-t^2| := by rw [sq_sub_sq,abs_mul,abs_of_nonneg (by linarith : 0 ≤ r+t),mul_comm]
    _ ≤ _ := by
      rcases he with ⟨h,g⟩|⟨h,g⟩
      · rw [abs_of_nonneg (by nlinarith : 0 ≤ r^2-t^2)]
        exact (sub_le_sub_left h _).trans (le_abs_self _)
      rw [abs_of_nonpos (by nlinarith : r^2-t^2 ≤ 0)]
      exact (neg_le_neg (sub_le_sub_left h _)).trans (neg_le_abs _)

end Weyl.Packets
