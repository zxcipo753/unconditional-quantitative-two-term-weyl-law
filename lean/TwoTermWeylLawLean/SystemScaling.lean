module

public import TwoTermWeylLawLean.SystemCutoffs
public import TwoTermWeylLawLean.StokesReduction
public import TwoTermWeylLawLean.Coefficients

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Systems
variable {d : ℕ} {Ω : Set (V d)} {F : Type} {A B : ℝ}

section
variable [AddCommGroup F] [Module ℂ F] {P : F → Prop} {M Q R : F → ℝ}

theorem dimensions_scale {μ : ℝ} (hμ : 0 < μ) (he : ∀ u, R u = μ * Q u)
    (c : Cut) (E : ℝ) :
    dimensions P M R c E = dimensions P M Q c (E / μ) := by
  have h (u : F) : c.test (R u) (E * M u) ↔ c.test (Q u) (E / μ * M u) := by
    rw [he,div_mul_eq_mul_div]
    cases c
    · exact (le_div_iff₀' hμ).symm
    · exact (lt_div_iff₀' hμ).symm
  ext n
  simp only [dimensions,mem_ofPred_eq,h]

theorem scale {μ : ℝ} (hμ : 0 < μ) (he : ∀ u, R u = μ * Q u)
    (h : Variational Ω P M Q 1 A B) :
    Variational Ω P M R 1 (A / Real.sqrt μ ^ d) (B / Real.sqrt μ ^ (d-1)) := by
  intro c
  refine ⟨fun E => by rw [dimensions_scale hμ he]; exact (h c).1 _,?_⟩
  have hr := (h c).2.rescale (Real.sqrt_pos.mpr hμ)
  simpa only [dimensions_scale hμ he,mul_one,div_pow,Real.sq_sqrt hμ.le] using hr

end

def UnitSlip (Ω : Set (V d)) : Prop :=
  ∀ r : ℝ, Variational Ω (fun u => mixed Ω .neumann u ∧ ∀ᵐ x ∂dx Ω, div u x = 0)
    (velocityMass Ω) (Slip.constantEnergy Ω 1 r) 1
    (((d:ℝ)-1) * a d) (((d:ℝ)-3) * b d)

theorem slip_iff : Slip.ConstantSlip Ω ↔ UnitSlip Ω := by
  constructor
  · intro h r
    simpa [speedFactor] using h 1 one_pos r
  intro h μ hμ r
  have hq (u) : Slip.constantEnergy Ω μ r u = μ * Slip.constantEnergy Ω 1 (r/μ) u := by
    unfold Slip.constantEnergy
    field_simp
  simpa only [speedFactor,mul_one_div] using scale hμ hq (h (r/μ))

def UnitElastic (Ω : Set (V d)) : Prop :=
  ∀ (w : Wall) (l : ℝ), 0 < d*l + 2 →
    Variational Ω (mixed Ω w) (velocityMass Ω)
      (fun u => 2 * strain Ω u + l * mass Ω (div u)) 1
      (a d * (((d:ℝ) - 1) + speedFactor d (Real.sqrt (l+2))))
      (w.sign * b d * (((d:ℝ) - 3) + speedFactor (d-1) (Real.sqrt (l+2))))

theorem elastic_factor {μ l : ℝ} (hμ : 0 < μ) (n : ℕ) (C y : ℝ) :
    C * (y + speedFactor n (Real.sqrt (l/μ+2))) / Real.sqrt μ ^ n =
      C * (y * speedFactor n (Real.sqrt μ) + speedFactor n (Real.sqrt (l+2*μ))) := by
  have he : Real.sqrt (l/μ+2) * Real.sqrt μ = Real.sqrt (l+2*μ) := by
    rw [← Real.sqrt_mul' _ hμ.le,add_mul,div_mul_cancel₀ _ hμ.ne']
  rw [← he,speedFactor,speedFactor,speedFactor,mul_pow,← div_div]
  ring

theorem elastic_iff : ElasticB Ω ↔ UnitElastic Ω := by
  constructor
  · intro h w l hl
    simpa [speedFactor] using h w l 1 one_pos (by simpa using hl)
  intro h w l μ hμ hl
  have ht : 0 < d*(l/μ) + 2 := by
    have hh := div_pos hl hμ
    rw [add_div,mul_div_cancel_right₀ _ hμ.ne',mul_div_assoc] at hh
    exact hh
  have he (u : VectorField d) : 2 * μ * strain Ω u + l * mass Ω (div u) =
      μ * (2 * strain Ω u + l/μ * mass Ω (div u)) := by
    field_simp
  have hh := scale hμ he (h w _ ht)
  rw [elastic_factor hμ,elastic_factor hμ] at hh
  exact hh

end Weyl.Systems
