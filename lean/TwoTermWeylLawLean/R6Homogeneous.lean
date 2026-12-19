module
public import TwoTermWeylLawLean.R6Trial

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

open Module
variable {m : ℕ} {w : V d → ℝ} {I : Finset ℕ}

theorem mass_scale (Ω : Set (V d)) (f : Func d) (a : ℂ) :
    mass Ω (a • f) = ‖a‖^2 * mass Ω f := by
  simp only [mass,Pi.smul_apply,norm_smul,mul_pow,integral_const_mul]

theorem energy_scale (Ω : Set (V d)) {f : Func d} (hf : ContDiff ℝ ∞ f) (a : ℂ) :
    energy Ω m (a • f) = ‖a‖^2 * energy Ω m f := by
  have he (x : V d) : ContDiffAt ℝ m f x := hf.contDiffAt.of_le (by simp)
  simp only [energy,coordJet,iteratedFDeriv_const_smul_apply (he _),
    smul_apply,norm_smul,mul_pow,← Finset.mul_sum,integral_const_mul]

theorem trial_dimension (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) (W : Submodule ℂ (Coefs I)) (E : ℝ)
    (he : ∀ z ∈ W, ‖z‖ = 1 →
      0 < mass Ω (trial S I w z) ∧ energy Ω m (trial S I w z) < E * mass Ω (trial S I w z))
    (c : Cut) : finrank ℂ W ∈ dimensions (clamped Ω m) (mass Ω) (energy Ω m) c E := by
  let b := Module.finBasis ℂ W
  let L := (trial S I w).comp W.subtype
  refine ⟨fun i => L (b i),fun a ha => ?_⟩
  let x := ∑ i, a i • b i
  have hx : x ≠ 0 := fun h => ha (funext (Fintype.linearIndependent_iff.mp b.linearIndependent a h))
  have hx' : 0 < ‖(x : Coefs I)‖ := norm_pos_iff.mpr (fun h => hx (Subtype.ext h))
  let r := ((‖(x : Coefs I)‖ : ℂ)⁻¹)
  have hr : ‖r • (x : Coefs I)‖ = 1 := by
    simp [r,norm_smul,hx'.ne']
  obtain ⟨h₁,h₂⟩ := he _ (W.smul_mem r x.property) hr
  have hf := clamped_trial hΩ h (x : Coefs I) hw hs m
  have hp : 0 < ‖r‖^2 := by simp [r]; positivity
  rw [map_smul,mass_scale] at h₁
  rw [map_smul,mass_scale,energy_scale Ω hf.1,mul_left_comm E] at h₂
  have ht := lt_of_mul_lt_mul_left h₂ hp.le
  have hi : ∑ i, a i • L (b i) = trial S I w (x : Coefs I) := by
    change _ = L x
    simp only [x,map_sum,map_smul]
  dsimp only
  rw [hi]
  exact ⟨hf,pos_of_mul_pos_right h₁ hp.le,by cases c; exact ht.le; exact ht⟩

end Weyl.Packets
