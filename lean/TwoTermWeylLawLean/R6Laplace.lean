module
public import TwoTermWeylLawLean.R6Moment
public import TwoTermWeylLawLean.JetCalculus

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

variable {f : Func d}

theorem laplace_mass (hΩ : Domain Ω) (hf : clamped Ω 2 f) :
    mass Ω (lap f) = energy Ω 2 f := by
  let g := fun i : Fin d => Clamped.deriv f (fun _ : Fin 2 => i)
  have hg (i) : MemLp (g i) 2 (dx Ω) :=
    bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (Clamped.smooth hf.1 _).continuous
  have hm : MemLp (lap f) 2 (dx Ω) := memLp_finsetSum Finset.univ (fun i _ => hg i)
  rw [← (Clamped.plancherel hΩ hm).2,← (Clamped.moment hΩ hf).2]
  apply integral_congr_ae
  filter_upwards with ξ
  have he : transform Ω (lap f) ξ = ∑ i, transform Ω (g i) ξ := by
    have hi (i) : Integrable (fun x => g i x * phase ξ x) (dx Ω) :=
      (hg i).integrable_mul (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (phase_smooth ξ).continuous)
    simp only [transform_eq hΩ.2.2.1]
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    simp only [lap,Finset.sum_mul,g,Clamped.deriv]
  have ht : transform Ω (lap f) ξ =
      -((rho ξ:ℂ)^2) * transform Ω f ξ := by
    rw [he]
    simp only [g,Clamped.transform_deriv hΩ hf,Fin.prod_univ_two,← sq,neg_sq,← Finset.sum_mul,symbol_sum]
    simp only [rho,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_pow]
  rw [ht,norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_of_nonneg (rho_nonneg ξ),
    mul_pow,frequency_eq]

theorem plate_agreement (hΩ : Domain Ω) (hf : clamped Ω 2 f) (α : ℝ) :
    plateEnergy Ω α f = energy Ω 2 f := by
  rw [plateEnergy,laplace_mass hΩ hf]
  ring

theorem normal_zero (hf : clamped Ω 2 f) (y : V d) (hy : y ∈ frontier Ω) :
    fderiv ℝ f y (normal Ω y) = 0 := by
  have he (i : Fin d) : fderiv ℝ f y (axis i) = 0 := by
    simpa only [coordJet,iteratedFDeriv_one_apply] using hf.2 y hy 1 (by decide) (fun _ => i)
  rw [← Jet.axis_expansion (normal Ω y),map_sum]
  simp [he]

end Weyl.Packets
