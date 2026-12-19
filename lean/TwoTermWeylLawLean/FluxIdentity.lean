module
public import TwoTermWeylLawLean.FluxTransport

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

namespace Flux

def direction (i j : Fin d) (c b : ℝ) := c • axis i + b • axis j

theorem normal_direction (i j : Fin d) (c b : ℝ) (x : V d) :
    (inner ℝ (normal Ω x) (direction i j c b) : ℂ) =
      (c:ℂ) * weight Ω i x + (b:ℂ) * weight Ω j x := by
  simp [direction,inner_add_right,inner_smul_right,axis,EuclideanSpace.inner_single_right,weight]

theorem directional (hΩ : Domain Ω) (u : traceGraph Ω) (i j : Fin d) (c b : ℝ) :
    Along Ω (direction i j c b) u.val.2
      (‖(c:ℂ) • u.val.1 (some i) + (b:ℂ) • u.val.1 (some j)‖^2) (‖u.val.1 none‖^2) := by
  refine ⟨sq_nonneg _,sq_nonneg _,fun φ hφ => ?_⟩
  let D := fun x => fderiv ℝ φ x (direction i j c b)
  let v := u.val.1 none
  let g := (c:ℂ) • u.val.1 (some i) + (b:ℂ) • u.val.1 (some j)
  have hi (k : Fin d) : Integrable (fun x => u.val.2 x * φ x * weight Ω k x) (area Ω) := by
    simp_rw [mul_assoc]
    exact (Lp.memLp _).integrable_mul (test_mem hΩ k hφ.continuous)
  have hb (k : Fin d) := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
    (smooth_partial hφ k).continuous
  have hj (k : Fin d) : Integrable (fun x => v x * partialAt k φ x) (dx Ω) :=
    (Lp.memLp v).integrable_mul (hb k)
  have hw : (∫ x, u.val.2 x * φ x * (inner ℝ (normal Ω x) (direction i j c b) : ℂ) ∂area Ω) =
      (c:ℂ) * ⟪wallTest Ω i φ,u.val.2⟫ + (b:ℂ) * ⟪wallTest Ω j φ,u.val.2⟫ := by
    rw [wallTest_eq hΩ i hφ.continuous,wallTest_eq hΩ j hφ.continuous,← integral_const_mul,
      ← integral_const_mul,← integral_add ((hi i).const_mul _) ((hi j).const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    rw [normal_direction]
    ring
  have hd : ⟪test Ω D,v⟫ = (c:ℂ) * ⟪test Ω (partialAt i φ),v⟫ +
      (b:ℂ) * ⟪test Ω (partialAt j φ),v⟫ := by
    have hm : MemLp D 2 (dx Ω) := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    rw [test_eq hm,test_eq (hb i),test_eq (hb j),← integral_const_mul,
      ← integral_const_mul,← integral_add ((hj i).const_mul _) ((hj j).const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [D,partialAt,direction,map_add,map_smul,Complex.real_smul]
    ring
  have he : (c:ℂ) * ⟪wallTest Ω i φ,u.val.2⟫ + (b:ℂ) * ⟪wallTest Ω j φ,u.val.2⟫ =
      ⟪test Ω φ,g⟫ + ⟪test Ω D,v⟫ := by
    rw [← u.property i φ hφ,← u.property j φ hφ,hd]
    unfold g v
    rw [inner_add_right,inner_smul_right,inner_smul_right]
    ring
  rw [hw,he]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))) 2).trans ?_
  change (‖test Ω φ‖ * ‖g‖ + ‖test Ω D‖ * ‖v‖)^2 ≤
    2 * (‖g‖^2 * ‖test Ω φ‖^2 + ‖v‖^2 * ‖test Ω D‖^2)
  linarith only [sq_nonneg (‖test Ω φ‖ * ‖g‖ - ‖test Ω D‖ * ‖v‖)]

end Flux

end Weyl.Strain
