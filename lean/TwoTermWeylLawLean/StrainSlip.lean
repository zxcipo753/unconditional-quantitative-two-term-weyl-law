module
public import TwoTermWeylLawLean.StrainTrace

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

theorem friction_lower (hΩ : Domain Ω) {μ : ℝ} (hμ : 0 < μ) (r : ℝ) :
    ∃ b : ℝ, ∀ u, allFields Ω u →
      μ * strain Ω u ≤ Slip.constantEnergy Ω μ r u + b*velocityMass Ω u := by
  obtain ⟨C,hC,h⟩ := trace hΩ
  let t := 1+|r| *C/μ
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have ht' : 0 < t := by linarith
  have hr : |r| * C ≤ μ*t := by
    unfold t
    rw [mul_add,mul_div_cancel₀ _ hμ.ne']
    linarith
  refine ⟨|r| * C * t,fun u hu => ?_⟩
  have hs := strain_nonneg Ω u
  have hw : 0 ≤ ∫ x, Slip.wallMass u x ∂area Ω :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : |r| * C * (strain Ω u / t) ≤ μ * strain Ω u :=
    (mul_le_mul_of_nonneg_right hr (div_nonneg hs ht'.le)).trans_eq (by field_simp)
  unfold Slip.constantEnergy
  linarith only [hb,mul_le_mul_of_nonneg_left (h u hu t ht) (abs_nonneg r),
    mul_le_mul_of_nonneg_right (neg_le_abs r) hw]

theorem slip (hΩ : Domain Ω) {μ : ℝ} (hμ : 0 < μ) (r : ℝ) :
    Growth Ω (fun u => mixed Ω .neumann u ∧ ∀ᵐ x ∂dx Ω, div u x = 0)
      (Slip.constantEnergy Ω μ r) := by
  obtain ⟨b,hb⟩ := friction_lower hΩ hμ r
  exact growth (b := b) hΩ hμ fun u hu => ⟨hu.1.1,hb u hu.1.1⟩

theorem friction (hΩ : Domain Ω) {μ : ℝ} (hμ : 0 < μ) {K : Friction d}
    (hK : HermitianTangential Ω K) :
    Growth Ω (fun u => mixed Ω .neumann u ∧ ∀ᵐ x ∂dx Ω, div u x = 0)
      (slipEnergy Ω μ K) := by
  obtain ⟨C,_,hC⟩ := Slip.slip_bounds hK μ
  obtain ⟨b,hb⟩ := friction_lower hΩ hμ (-C)
  exact growth (b := b) hΩ hμ fun u hu =>
    ⟨hu.1.1,(hb u hu.1.1).trans (add_le_add (hC u hu.1).1 le_rfl)⟩

theorem elasticity (hΩ : Domain Ω) (w : Wall) {l μ : ℝ}
    (hμ : 0 < μ) (hl : 0 < d*l+2*μ) :
    Growth Ω (mixed Ω w) (fun u => 2*μ*strain Ω u + l*mass Ω (div u)) := by
  refine growth (a := min (2*μ) (d*l+2*μ)) (b := 0) hΩ (lt_min (by positivity) hl)
    fun u hu => ⟨hu.1,?_⟩
  rw [zero_mul,add_zero]
  rcases le_total 0 l with h|h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (strain_nonneg Ω u)).trans
      (le_add_of_nonneg_right (mul_nonneg h (integral_nonneg fun _ => sq_nonneg _)))
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (strain_nonneg Ω u)).trans ?_
  linarith [mul_le_mul_of_nonpos_left (div_bound hu.1) h]

end Weyl.Strain
