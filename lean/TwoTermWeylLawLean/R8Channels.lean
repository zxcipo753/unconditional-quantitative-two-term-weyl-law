module
public import TwoTermWeylLawLean.R8PhaseGap
public import TwoTermWeylLawLean.R8FormCount

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Phase
open Windows Packets HalfSpace Upgrade58.NonlocalRobinTraceNorm
variable {d p m : ℕ} {Ω : Set (V d)} {N M : ℝ → ℝ} {A B C : ℝ}

variable {R : Wall → ℝ → ℝ}

/-- Subtracting d−1 scalar shear copies and a scalar longitudinal copy
removes the entire pressure speed dependence, even at finite Abel time. -/
theorem elastic_cancel (hd : 2 ≤ d) (w : Wall) (c t : ℝ) :
    elastic w d 1 c t - (((d:ℝ)-1)*scalar w d t + scalar w d t * speedFactor (d-1) c) =
      -2 * scalar w d t := by
  simp only [elastic,shear,forms,trace_eq,ite_true,degree_one_surface hd,speedFactor,one_pow,
    div_one,scalar]
  ring

theorem slip_cancel (hd : 2 ≤ d) (t : ℝ) :
    shear .neumann d 1 t - ((d:ℝ)-1)*face d t = -2 * face d t := by
  simp only [shear,forms,trace_eq,ite_true,degree_one_surface hd,speedFactor,one_pow,
    div_one,Wall.sign]
  ring

def acoustic (d : ℕ) (N : ℝ → ℝ) (l t : ℝ) :=
  ((d:ℝ)-1)*N t + N (t / Real.sqrt (l+2))

theorem acoustic_law (hΩ : Domain Ω) (hR : reference Ω R) (w : Wall)
    {l : ℝ} (hl : 0 < d*l+2) :
    Law Ω (acoustic d (R w) l)
      (a d * (((d:ℝ)-1)+speedFactor d (Real.sqrt (l+2))))
      (w.sign*b d * (((d:ℝ)-1)+speedFactor (d-1) (Real.sqrt (l+2)))) := by
  have hd : (2:ℝ) ≤ d := by exact_mod_cast hΩ.1
  have hc : 0 < Real.sqrt (l+2) := Real.sqrt_pos.mpr (by nlinarith)
  convert (multiple (hR w) ((d:ℝ)-1)).add ((hR w).rescale hc) using 1
  · rfl
  · simp only [speedFactor,div_eq_mul_inv]; ring
  · simp only [speedFactor,div_eq_mul_inv]; ring

def ElasticGaps (Ω : Set (V d)) (R : Wall → ℝ → ℝ) :=
  ∀ w : Wall, ∀ l : ℝ, 0 < d*l+2 →
    Gap Ω (elasticCount Ω w l) (acoustic d (R w) l) (fun t => -2 * scalar w d t)

theorem elastic_iff (hΩ : Domain Ω) (hR : reference Ω R) :
    ElasticGaps Ω R ↔ ElasticMeans Ω := by
  rw [elastic_means hΩ]
  refine forall_congr' fun w => forall_congr' fun l => forall_congr' fun hl => ?_
  rw [variational_iff_closed le_rfl,and_iff_right ((Strain.elastic hΩ w hl).1 .closed)]
  apply gap_iff (acoustic_law hΩ hR w hl)
  convert (scalar_limit hΩ.1 w).const_mul (-2) using 2
  ring
end Weyl.Phase
