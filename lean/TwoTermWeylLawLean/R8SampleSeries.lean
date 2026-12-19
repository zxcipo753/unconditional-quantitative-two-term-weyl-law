module
public import TwoTermWeylLawLean.R8DilatedCount

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

theorem sample_series (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (c : Cut) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hl : Tendsto r atTop atTop)
    (hs : Summable fun i => (r i)⁻¹) :
    ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), Summable fun i => sampled S R c (r i) x := by
  let f := fun i x => √(sampled S R c (r i) x)
  have he (i x) : (f i x)^2 = sampled S R c (r i) x :=
    Real.sq_sqrt (div_nonneg (abs_nonneg _) (pow_nonneg (hr i).le _))
  have hi := sample_sum hΩ hD ht hu hS hR c hr hl hs
  have hh := Packets.square_ae (μ:=volume.restrict (Ioc (0:ℝ) 1)) (f:=f)
    (by intro i; simp_rw [he]; exact sampled_int hS hR c (hr i))
    (by simp_rw [he]; exact hi)
  simpa only [he] using hh

/-- Surface-order agreement on almost every dilated sequence. -/
theorem sample_surface (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (c : Cut) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hl : Tendsto r atTop atTop)
    (hs : Summable fun i => (r i)⁻¹) :
    ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),
      (fun i => count S.μ c 1 (r i * √x) - count R.μ c 1 (r i * √x)) =o[atTop]
        (fun i => (r i * √x)^(d-1)) := by
  filter_upwards [sample_series hΩ hD ht hu hS hR c hr hl hs,
    ae_restrict_mem measurableSet_Ioc] with x hx hx'
  have hp : 0 < √x := Real.sqrt_pos.mpr hx'.1
  refine isLittleO_iff.mpr fun ε he => ?_
  have hn : 0 < ε * (√x)^(d-1) := by positivity
  filter_upwards [hx.tendsto_atTop_zero.eventually (gt_mem_nhds hn)] with i hi
  have ht' := hr i
  change |count S.μ c 1 (√((r i)^2*x)) - count R.μ c 1 (√((r i)^2*x))| /
    (r i)^(d-1) < ε * (√x)^(d-1) at hi
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht'.le] at hi
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity :
    0 < (r i * √x)^(d-1)),mul_pow]
  exact ((div_lt_iff₀ (by positivity : 0 < (r i)^(d-1))).mp hi).le.trans_eq (by ring)

end Weyl.Riesz
