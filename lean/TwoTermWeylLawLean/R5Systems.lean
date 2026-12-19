module
public import TwoTermWeylLawLean.R5Reference
public import TwoTermWeylLawLean.R5Translate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

def elasticCount (Ω : Set (V d)) (w : Wall) (l : ℝ) :=
  trialCount Ω (mixed Ω w) (fun u => 2 * strain Ω u + l * mass Ω (div u))

def slipSpace (Ω : Set (V d)) (u : VectorField d) :=
  mixed Ω .neumann u ∧ ∀ᵐ x ∂dx Ω, div u x = 0

def slipCount (Ω : Set (V d)) (r : ℝ) :=
  trialCount Ω (slipSpace Ω) (Slip.constantEnergy Ω 1 r)

def ElasticComparison (Ω : Set (V d)) :=
  ∀ (w : Wall) (l : ℝ), 0 < d*l+2 → NearCounts d (elasticCount Ω w l) (branches Ω w l)

def SlipComparison (Ω : Set (V d)) :=
  ∀ k : ℕ, NearCounts d (slipCount Ω (-k)) (transverse Ω .neumann) ∧
    NearCounts d (slipCount Ω k) (transverse Ω .neumann)

theorem elastic_comparison (hΩ : Domain Ω) (hf : FormMeans Ω) :
    ElasticComparison Ω ↔ ElasticMeans Ω := by
  refine forall_congr' fun w => forall_congr' fun l => forall_congr' fun hl => ?_
  obtain ⟨hm,ht⟩ := branch_law hΩ hf w hl
  have ho : MonotoneOn (elasticCount Ω w l) (Ioi 0) := by
    apply trial_order
    simpa only [mul_one] using Strain.elasticity hΩ w (l:=l) one_pos (by simpa only [mul_one] using hl)
  exact (distance_law hΩ ho hm ht).trans (average_iff hΩ ho).symm

theorem slip_order (Ω : Set (V d)) {r s : ℝ} (h : r ≤ s) (u : VectorField d) :
    Slip.constantEnergy Ω 1 r u ≤ Slip.constantEnergy Ω 1 s u :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right h
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem slip_comparison (hΩ : Domain Ω) (hf : FormMeans Ω) :
    SlipComparison Ω ↔ SlipMeans Ω := by
  obtain ⟨hm,ht⟩ := transverse_law hΩ hf .neumann
  simp only [Wall.sign,one_mul] at ht
  have he (r : ℝ) : NearCounts d (slipCount Ω r) (transverse Ω .neumann) ↔
      Variational Ω (slipSpace Ω) (velocityMass Ω) (Slip.constantEnergy Ω 1 r) 1
        (((d:ℝ)-1)*a d) (((d:ℝ)-3)*b d) := by
    have hg : Strain.Growth Ω (slipSpace Ω) (Slip.constantEnergy Ω 1 r) := Strain.slip hΩ one_pos r
    rw [variational_iff_closed le_rfl,and_iff_right (hg.1 .closed)]
    exact distance_law hΩ (trial_order hg) hm ht
  rw [slip_means hΩ]
  constructor
  · intro h r
    obtain ⟨k,hk⟩ := exists_nat_gt |r|
    exact variational_sandwich ((he _).mp (h k).1) ((he _).mp (h k).2) fun u _ =>
      ⟨slip_order Ω (by linarith [neg_le_abs r]) u,
        slip_order Ω ((le_abs_self _).trans hk.le) u⟩
  exact fun h k => ⟨(he _).mpr (h _),(he _).mpr (h _)⟩


end Weyl.Windows
