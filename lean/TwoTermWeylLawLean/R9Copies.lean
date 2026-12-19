module
public import TwoTermWeylLawLean.R8Reductions
public import TwoTermWeylLawLean.R6Natural
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal
namespace Weyl.Phase
open Windows Packets HalfSpace Upgrade58.NonlocalRobinTraceNorm
variable {d p m : ℕ} {Ω : Set (V d)} {N M : ℝ → ℝ} {A B : ℝ} {R : Wall → ℝ → ℝ}

def matchAt (d : ℕ) (N M : ℝ → ℝ) :=
  Tendsto (fun t => (N t - M t)/t^(d-1)) atTop (𝓝 0)

theorem match_iff (h : Law Ω M A B) : matchAt d N M ↔ Law Ω N A B := by
  simpa [Gap,matchAt] using (gap_iff (B:=B) (N:=N) h (phase:=fun _ => 0)
    (by rw [sub_self]; exact tendsto_const_nhds))

def opposite : Wall → Wall
  | .neumann => .dirichlet
  | .dirichlet => .neumann

theorem opposite_sign (w : Wall) : (opposite w).sign = -w.sign := by
  cases w <;> simp [Wall.sign,opposite]

/-- One opposite-wall copy supplies the entire two-unit surface correction. -/
def shearCopies (d : ℕ) (R : Wall → ℝ → ℝ) (w : Wall) (t : ℝ) :=
  ((d:ℝ)-2)*R w t + R (opposite w) t

theorem shear_law (hR : reference Ω R) (w : Wall) :
    Law Ω (shearCopies d R w) (((d:ℝ)-1)*a d) (w.sign*((d:ℝ)-3)*b d) := by
  convert (multiple (hR w) ((d:ℝ)-2)).add (hR (opposite w)) using 1
  · rfl
  · ring
  · rw [opposite_sign]; ring

def pressureCopies (d : ℕ) (R : Wall → ℝ → ℝ) (w : Wall) (l t : ℝ) :=
  shearCopies d R w t + R w (t / Real.sqrt (l+2))

theorem pressure_law (hΩ : Domain Ω) (hR : reference Ω R) (w : Wall)
    {l : ℝ} (hl : 0 < d*l+2) :
    Law Ω (pressureCopies d R w l)
      (a d * (((d:ℝ)-1)+speedFactor d (Real.sqrt (l+2))))
      (w.sign*b d * (((d:ℝ)-3)+speedFactor (d-1) (Real.sqrt (l+2)))) := by
  have hd : (2:ℝ) ≤ d := by exact_mod_cast hΩ.1
  have hc : 0 < Real.sqrt (l+2) := Real.sqrt_pos.mpr (by nlinarith)
  convert (shear_law hR w).add ((hR w).rescale hc) using 1
  · rfl
  · simp only [speedFactor,div_eq_mul_inv]; ring
  · simp only [speedFactor,div_eq_mul_inv]; ring

def ElasticCopies (Ω : Set (V d)) (R : Wall → ℝ → ℝ) :=
  ∀ w : Wall, ∀ l : ℝ, 0 < d*l+2 →
    matchAt d (elasticCount Ω w l) (pressureCopies d R w l)

def SlipCopies (Ω : Set (V d)) (R : Wall → ℝ → ℝ) :=
  ∀ r : ℝ, matchAt d (slipCount Ω r) (shearCopies d R .neumann)

theorem elastic_copies (hΩ : Domain Ω) (hR : reference Ω R) :
    ElasticCopies Ω R ↔ ElasticB Ω := by
  rw [Systems.elastic_iff]
  refine forall_congr' fun w => forall_congr' fun l => forall_congr' fun hl => ?_
  rw [variational_iff_closed le_rfl,and_iff_right ((Strain.elastic hΩ w hl).1 .closed)]
  exact match_iff (pressure_law hΩ hR w hl)

theorem slip_copies (hΩ : Domain Ω) (hR : reference Ω R) :
    SlipCopies Ω R ↔ StokesB Ω := by
  rw [Slip.stokes_iff_constant hΩ,Systems.slip_iff]
  refine forall_congr' fun r => ?_
  rw [variational_iff_closed le_rfl,and_iff_right ((Strain.slip hΩ one_pos r).1 .closed)]
  have h := shear_law hR .neumann
  rw [Wall.sign,one_mul] at h
  exact match_iff h

end Weyl.Phase
