module
public import TwoTermWeylLawLean.R9Copies

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal
namespace Weyl.Phase
open Windows Packets HalfSpace Upgrade58.NonlocalRobinTraceNorm
variable {d p m : ℕ} {Ω : Set (V d)} {N M : ℝ → ℝ} {A B : ℝ} {R : Wall → ℝ → ℝ}

/-- A signed scalar combination. Its excess over Dirichlet has zero volume term. -/
def blend (d : ℕ) (R : Wall → ℝ → ℝ) (e t : ℝ) :=
  R .dirichlet t + e/(2*b d)*(R .neumann t - R .dirichlet t)

theorem blend_law (hR : reference Ω R) (e : ℝ) :
    Law Ω (blend d R e) (a d) (-b d + e) := by
  have hb : 0 < b d := div_pos (coefficient_pos _) (by norm_num)
  convert (hR .dirichlet).add
    (multiple ((hR .neumann).subtract (hR .dirichlet)) (e/(2*b d))) using 1
  · rfl
  · ring
  · simp only [Wall.sign]
    field_simp
    ring

theorem clamp_copy_law (hΩ : Domain Ω) (hR : reference Ω R) (hm : 2 ≤ m) :
    Law Ω (blend d R (-penalty m d)) (a d) (clampCoeff m d) := by
  rw [coefficient_eq hΩ.1 hm,sub_eq_add_neg]
  exact blend_law hR _

/-- The phase calibration is exact for any fixed Abel time, including zero. -/
theorem free_copy_law (hΩ : Domain Ω) (hR : reference Ω R)
    {α : ℝ} (ha : -1 / ((d:ℝ)-1) < α) (hb : α < 1) (τ : ℝ) :
    Law Ω (blend d R (freeFace d α τ + face d τ)) (a d) (freeCoeff d α) := by
  have he := face_difference hΩ.1 (by decide : 2 ≤ 2) ha hb τ
  rw [coefficient_eq hΩ.1 (by decide : 2 ≤ 2)] at he
  convert blend_law hR (freeFace d α τ + face d τ) using 1
  linarith only [he]

def PlateCopies (Ω : Set (V d)) (R : Wall → ℝ → ℝ) (τ : ℝ) :=
  ∀ α : ℝ, -1 / ((d:ℝ)-1) < α → α < 1 →
    let compare := fun P => matchAt d (plateN Ω P α .closed)
    compare (fun u => ContDiff ℝ ∞ u ∧ ∀ y ∈ frontier Ω, u y = 0) (R .dirichlet) ∧
    compare (fun u => ContDiff ℝ ∞ u ∧ ∀ y ∈ frontier Ω,
      fderiv ℝ u y (normal Ω y) = 0) (R .neumann) ∧
    compare (fun u => ContDiff ℝ ∞ u) (blend d R (freeFace d α τ + face d τ))

def HigherCopies (Ω : Set (V d)) (R : Wall → ℝ → ℝ) (τ : ℝ) :=
  (∀ m : ℕ, 2 ≤ m → matchAt d (clampN Ω m .closed) (blend d R (-penalty m d))) ∧
  PlateCopies Ω R τ

theorem plate_match (hΩ : Domain Ω) {α : ℝ} (ha : -1 / ((d:ℝ)-1) < α) (hb : α < 1)
    {P : Func d → Prop} (hp : ∀ f, P f → ContDiff ℝ ∞ f) (h : Law Ω M (a d) B) :
    matchAt d (plateN Ω P α .closed) M ↔
      TrialMeans Ω P (mass Ω) (plateEnergy Ω α) 2 (a d) B := by
  have hi := fun E => Plate.bounded hΩ E ha hb hp .closed
  rw [trial_iff hΩ (by decide : 1 ≤ 2) hi,variational_iff_closed (by decide : 1 ≤ 2),
    and_iff_right hi]
  exact match_iff h

theorem higher_copies (hΩ : Domain Ω) (hR : reference Ω R) (τ : ℝ) :
    HigherCopies Ω R τ ↔ HigherTail Ω := by
  apply and_congr
  · refine forall_congr' fun m => forall_congr' fun hm => ?_
    have hm' : 1 ≤ m := by omega
    have hb := Clamped.bounded hΩ hm' .closed
    rw [trial_iff hΩ hm' hb,variational_iff_closed hm',and_iff_right hb]
    exact match_iff (clamp_copy_law hΩ hR hm)
  refine forall_congr' fun α => forall_congr' fun ha => forall_congr' fun hb => ?_
  have hd := hR .dirichlet
  have hn := hR .neumann
  rw [Wall.sign,neg_one_mul] at hd
  rw [Wall.sign,one_mul] at hn
  exact and_congr (plate_match hΩ ha hb (fun _ h => h.1) hd)
    (and_congr (plate_match hΩ ha hb (fun _ h => h.1) hn)
      (plate_match hΩ ha hb (fun _ h => h) (free_copy_law hΩ hR ha hb τ)))

theorem higher_spec (hΩ : Domain Ω) (hR : reference Ω R) (τ : ℝ)
    (hm : MixedTests Ω) (hf : FormMeans Ω) : HigherCopies Ω R τ ↔ HigherB Ω := by
  rw [higher_copies hΩ hR,higher_tail hΩ hm hf,higher_means hΩ,Systems.higher_iff hΩ]

end Weyl.Phase
