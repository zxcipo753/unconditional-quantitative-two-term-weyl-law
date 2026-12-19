module
public import TwoTermWeylLawLean.WindowPositive
public import TwoTermWeylLawLean.StrainSlip
public import TwoTermWeylLawLean.HigherLaws

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d} {T U : Operator Ω}

open Systems

def TrialMeans {F : Type} [AddCommGroup F] [Module ℂ F] (Ω : Set (V d))
    (P : F → Prop) (M Q : F → ℝ) (m : ℕ) (A B : ℝ) :=
  AverageLaw Ω (fun t => (sSup (dimensions P M Q .closed (t^(2*m))) : ℕ)) A B

theorem trial_iff {F : Type} [AddCommGroup F] [Module ℂ F] {P : F → Prop}
    {M Q : F → ℝ} {m : ℕ} (hΩ : Domain Ω) (hm : 1 ≤ m)
    (hb : ∀ E, BddAbove (dimensions P M Q .closed E)) :
    TrialMeans Ω P M Q m A B ↔ Variational Ω P M Q m A B := by
  rw [variational_iff_closed hm,and_iff_right hb]
  apply average_iff hΩ
  intro x hx y _ hxy
  apply Nat.cast_le.mpr
  apply csSup_le_csSup' (hb _)
  rintro n ⟨u,hu⟩
  refine ⟨u,fun z hz => ?_⟩
  obtain ⟨hp,hq,he⟩ := hu z hz
  exact ⟨hp,hq,le_trans he (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (le_of_lt hx) hxy _) hq.le)⟩

def ElasticMeans (Ω : Set (V d)) : Prop :=
  ∀ (w : Wall) (l : ℝ), 0 < d*l + 2 →
    TrialMeans Ω (mixed Ω w) (velocityMass Ω)
      (fun u => 2 * strain Ω u + l * mass Ω (div u)) 1
      (a d * (((d:ℝ) - 1) + speedFactor d (Real.sqrt (l+2))))
      (w.sign * b d * (((d:ℝ) - 3) + speedFactor (d-1) (Real.sqrt (l+2))))

def SlipMeans (Ω : Set (V d)) : Prop :=
  ∀ r : ℝ, TrialMeans Ω (fun u => mixed Ω .neumann u ∧ ∀ᵐ x ∂dx Ω, div u x = 0)
    (velocityMass Ω) (Slip.constantEnergy Ω 1 r) 1
    (((d:ℝ)-1) * a d) (((d:ℝ)-3) * b d)

theorem elastic_means (hΩ : Domain Ω) : ElasticMeans Ω ↔ UnitElastic Ω :=
  forall_congr' fun w => forall_congr' fun _ => forall_congr' fun hl =>
    trial_iff hΩ le_rfl ((Strain.elastic hΩ w hl).1 .closed)

theorem slip_means (hΩ : Domain Ω) : SlipMeans Ω ↔ UnitSlip Ω :=
  forall_congr' fun r => trial_iff hΩ le_rfl ((Strain.slip hΩ one_pos r).1 .closed)

def HigherMeans (Ω : Set (V d)) : Prop :=
  (∀ m : ℕ, 1 ≤ m → TrialMeans Ω (clamped Ω m) (mass Ω) (energy Ω m) m (a d) (clampCoeff m d)) ∧
  ∀ α : ℝ, -1 / ((d : ℝ) - 1) < α → α < 1 →
    let P := fun (T : Func d → Prop) =>
      TrialMeans Ω (fun u => ContDiff ℝ ∞ u ∧ T u) (mass Ω) (plateEnergy Ω α) 2 (a d)
    P (fun u => ∀ y ∈ frontier Ω, u y = 0) (-b d) ∧
    P (fun u => ∀ y ∈ frontier Ω, fderiv ℝ u y (normal Ω y) = 0) (b d) ∧
    TrialMeans Ω (fun u => ContDiff ℝ ∞ u) (mass Ω) (plateEnergy Ω α) 2 (a d) (freeCoeff d α)

theorem higher_means (hΩ : Domain Ω) : HigherMeans Ω ↔ HigherLaws Ω := by
  rw [← higher_iff hΩ]
  apply and_congr
  · exact forall_congr' fun m => forall_congr' fun hm =>
      trial_iff hΩ hm (Clamped.bounded hΩ hm .closed)
  refine forall_congr' fun α => forall_congr' fun ha => forall_congr' fun hb => ?_
  have hp {P : Func d → Prop} {C : ℝ} (h : ∀ u, P u → ContDiff ℝ ∞ u) :=
    trial_iff (A:=a d) (B:=C) (M:=mass Ω) (Q:=plateEnergy Ω α) hΩ (by decide : 1 ≤ 2)
      (fun E => Plate.bounded hΩ E ha hb h .closed)
  exact and_congr (hp fun _ h => h.1) (and_congr (hp fun _ h => h.1) (hp fun _ h => h))

def FormMeans (Ω : Set (V d)) : Prop :=
  (∀ p, p ≤ d → ∀ w : Wall,
    PositiveMeans Ω (hodgeMode (p := p) Ω w false) (formPair Ω)
      (Nat.choose d p * a d) (w.sign * diffChoose (d-1) p * b d)) ∧
  ∀ p, 0 < p → p < d → ∀ w : Wall,
    PositiveMeans Ω (hodgeMode (p := p) Ω w true) (formPair Ω)
      (Nat.choose (d-1) p * a d) (w.sign * diffChoose (d-2) p * b d)

theorem form_means (hΩ : Domain Ω) : FormMeans Ω ↔ InteriorForms Ω := by
  have ha : 0 < a d := div_pos (div_pos (by positivity)
    (Real.Gamma_pos_of_pos (by positivity))) (by positivity)
  apply and_congr
  · exact forall_congr' fun p => forall_congr' fun hp => forall_congr' fun _ =>
      positive_iff hΩ (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hp)) ha)
  exact forall_congr' fun p => forall_congr' fun _ => forall_congr' fun hp =>
    forall_congr' fun _ => positive_iff hΩ (mul_pos
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) ha)

end Weyl.Windows
