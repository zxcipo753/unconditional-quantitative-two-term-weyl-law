module
public import TwoTermWeylLawLean.R8SharpTransfer

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

def massRatio (hS : Realization Ω D T S) (t : ℝ) :=
  bandMass hS (lowSet hS .closed t) / t^d

/-- Along scalar shifts of any symmetric boundary operator the two
endpoint trace masses give supporting lines to the Riesz sum. -/
theorem trace_squeeze (hΩ : Domain Ω) (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    {a : ℝ} (he : U-T = constantOp Ω a) {t : ℝ} (hp : 0 < t) :
    -a * massRatio hS t ≤ (total hR t - total hS t)/t^d ∧
    (total hR t - total hS t)/t^d ≤ -a * massRatio hR t := by
  have h₁ := total_ordered_cost hΩ hu hR hS (k:=a) (fun x => by
    rw [he,constantOp_diag]) t
  have h₂ := total_ordered_cost hΩ ht hS hR (k:=-a) (fun x => by
    rw [← neg_sub U T,he,show (-constantOp Ω a) x = -constantOp Ω a x from rfl,
      inner_neg_right,Complex.neg_re,constantOp_diag,neg_mul]) t
  simp only [massRatio,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity),
    div_le_div_of_nonneg_right h₂ (by positivity)⟩

theorem trace_transfer (hΩ : Domain Ω) (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    {a L A B : ℝ} (he : U-T = constantOp Ω a)
    (hs : Tendsto (massRatio hS) atTop (𝓝 L))
    (hr : Tendsto (massRatio hR) atTop (𝓝 L)) {c : Cut}
    (h : Law Ω (count S.μ c 1) A B) : Law Ω (count R.μ c 1) A B := by
  apply sharp_transfer (le_trans (by decide) hΩ.1) hS hR h
  apply slow_of_limit hS hR (L:=-a*L)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hs.const_mul (-a)) (hr.const_mul (-a))
    ((eventually_gt_atTop (0:ℝ)).mono fun _ hp => (trace_squeeze hΩ ht hu hS hR he hp).1)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ hp => (trace_squeeze hΩ ht hu hS hR he hp).2)

end Weyl.Riesz
