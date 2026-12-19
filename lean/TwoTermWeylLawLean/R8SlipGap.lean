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

def SlipGaps (Ω : Set (V d)) (R : Wall → ℝ → ℝ) :=
  ∀ r : ℝ, Gap Ω (slipCount Ω r) (fun t => ((d:ℝ)-1)*R .neumann t)
    (fun t => -2 * face d t)

theorem slip_iff (hΩ : Domain Ω) (hR : reference Ω R) :
    SlipGaps Ω R ↔ SlipMeans Ω := by
  rw [slip_means hΩ]
  refine forall_congr' fun r => ?_
  rw [variational_iff_closed le_rfl,and_iff_right ((Strain.slip hΩ one_pos r).1 .closed)]
  apply gap_iff (multiple (hR .neumann) ((d:ℝ)-1))
  convert (face_limit hΩ.1).const_mul (-2) using 2
  simp only [Wall.sign]
  ring

theorem controls_iff (hΩ : Domain Ω) (hR : reference Ω R) (hf : FormMeans Ω) :
    (∀ k : ℕ,
      let P := fun r => Gap Ω (slipCount Ω r)
        (fun t => ((d:ℝ)-1)*R .neumann t) (fun t => -2 * face d t)
      P (-k) ∧ P k) ↔ SlipComparison Ω := by
  obtain ⟨hm,ht⟩ := transverse_law hΩ hf .neumann
  simp only [Wall.sign,one_mul] at ht
  have he (r : ℝ) : Gap Ω (slipCount Ω r) (fun t => ((d:ℝ)-1)*R .neumann t)
      (fun t => -2 * face d t) ↔ NearCounts d (slipCount Ω r) (transverse Ω .neumann) := by
    rw [distance_law (N:=slipCount Ω r) hΩ (trial_order (Strain.slip hΩ one_pos r)) hm ht]
    apply gap_iff (multiple (hR .neumann) ((d:ℝ)-1))
    convert (face_limit hΩ.1).const_mul (-2) using 2
    simp only [Wall.sign]
    ring
  exact forall_congr' fun k => and_congr (he (-k)) (he k)

end Weyl.Phase
