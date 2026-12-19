module

public import TwoTermWeylLawLean.FrictionBounds

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexConjugate

namespace Weyl

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

namespace Slip
open Boundary
open scoped RealInnerProductSpace

def tangentFriction (Ω : Set (V d)) (r : ℝ) : Friction d :=
  fun y i j => (r:ℂ) * ((if i = j then 1 else 0) - weight Ω i y * weight Ω j y)

theorem tangent_action (Ω : Set (V d)) (r : ℝ) (y : V d) (z : Fin d → ℂ) (i : Fin d) :
    (∑ j, tangentFriction Ω r y i j * z j) =
      (r:ℂ) * (z i - weight Ω i y * ∑ j, weight Ω j y * z j) := by
  simp only [tangentFriction,mul_assoc,sub_mul,ite_mul,one_mul,zero_mul,
    ← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem tangent_admissible (hΩ : Domain Ω) (r : ℝ) :
    HermitianTangential Ω (tangentFriction Ω r) := by
  constructor
  · intro i j
    refine memLp_top_of_bound (measurable_const.mul (measurable_const.sub
      ((weight_meas Ω i).mul (weight_meas Ω j)))).aestronglyMeasurable (‖(r:ℂ)‖ * (1+1)) ?_
    filter_upwards [weight_bound hΩ i,weight_bound hΩ j] with y hi hj
    unfold tangentFriction
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
    · split <;> simp
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hj).trans hi
  filter_upwards [wall_ae Ω] with y hy
  constructor
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [tangentFriction,weight,Complex.star_def,map_mul,map_sub,
      Complex.conj_ofReal]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij,Ne.symm hij,mul_comm]
  · intro i
    have hr : ∑ j, normal Ω y j * normal Ω y j = 1 := by
      have he := real_inner_self_eq_norm_sq (normal Ω y)
      rw [normal_norm hΩ hy,PiLp.inner_apply] at he
      simpa [sq] using he
    have hz : ∑ j, weight Ω j y * weight Ω j y = 1 := by
      unfold weight
      exact_mod_cast hr
    change (∑ j, tangentFriction Ω r y i j * weight Ω j y) = 0
    rw [tangent_action Ω r y (fun j => weight Ω j y),hz,mul_one,sub_self,mul_zero]

theorem tangent_energy (μ r : ℝ) {u : VectorField d} (hu : mixed Ω .neumann u) :
    slipEnergy Ω μ (tangentFriction Ω r) u = constantEnergy Ω μ r u := by
  unfold slipEnergy constantEnergy
  rw [← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [hu.2] with y hy
  have he : ∑ i, weight Ω i y * (u.entry i).tr y = 0 := hy
  have h (i : Fin d) : (∑ j, tangentFriction Ω r y i j * (u.entry j).tr y *
      conj ((u.entry i).tr y)) = ((r * ‖(u.entry i).tr y‖^2 : ℝ) : ℂ) := by
    rw [← Finset.sum_mul,tangent_action Ω r y (fun j => (u.entry j).tr y),he,
      mul_zero,sub_zero,mul_assoc,Complex.mul_conj,Complex.sq_norm,Complex.ofReal_mul]
  simp_rw [h]
  rw [← Complex.ofReal_sum,Complex.ofReal_re,← Finset.mul_sum]
  rfl

def ConstantSlip (Ω : Set (V d)) : Prop :=
  ∀ μ : ℝ, 0 < μ → ∀ r : ℝ,
    Variational Ω (fun u => mixed Ω .neumann u ∧ ∀ᵐ x ∂dx Ω, div u x = 0)
      (velocityMass Ω) (constantEnergy Ω μ r) 1
      (((d : ℝ) - 1) * a d * speedFactor d (Real.sqrt μ))
      (((d : ℝ) - 3) * b d * speedFactor (d-1) (Real.sqrt μ))

theorem stokes_iff_constant (hΩ : Domain Ω) : StokesB Ω ↔ ConstantSlip Ω := by
  constructor
  · intro h μ hμ r
    have he := h μ hμ _ (tangent_admissible hΩ r)
    exact variational_sandwich he he fun _ hu =>
      ⟨(tangent_energy μ r hu.1).le,(tangent_energy μ r hu.1).ge⟩
  · intro h μ hμ K hK
    obtain ⟨C,_,hc⟩ := slip_bounds hK μ
    exact variational_sandwich (h μ hμ (-C)) (h μ hμ C) fun u hu => hc u hu.1

end Slip
end Weyl
