module
public import TwoTermWeylLawLean.SystemScaling
public import TwoTermWeylLawLean.PlateBounded
public import TwoTermWeylLawLean.ClampedDimensions

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Systems
variable {d : ℕ} {Ω : Set (V d)} {F : Type} {A B : ℝ}

def principalLaw (Ω : Set (V d)) (P : Func d → Prop) (Q : Func d → ℝ)
    (m : ℕ) (B : ℝ) : Prop :=
  Law Ω (fun t => (sSup (dimensions P (mass Ω) Q .closed (t^(2*m))) : ℕ)) (a d) B

def HigherLaws (Ω : Set (V d)) : Prop :=
  (∀ m : ℕ, 1 ≤ m → principalLaw Ω (clamped Ω m) (energy Ω m) m (clampCoeff m d)) ∧
  ∀ α : ℝ, -1 / ((d : ℝ) - 1) < α → α < 1 →
    let P := fun (T : Func d → Prop) =>
      principalLaw Ω (fun u => ContDiff ℝ ∞ u ∧ T u) (plateEnergy Ω α) 2
    P (fun u => ∀ y ∈ frontier Ω, u y = 0) (-b d) ∧
    P (fun u => ∀ y ∈ frontier Ω, fderiv ℝ u y (normal Ω y) = 0) (b d) ∧
    principalLaw Ω (fun u => ContDiff ℝ ∞ u) (plateEnergy Ω α) 2 (freeCoeff d α)

theorem plate_iff (hΩ : Domain Ω) {α : ℝ}
    (ha : -1 / ((d : ℝ) - 1) < α) (hb : α < 1)
    {P : Func d → Prop} (hP : ∀ f, P f → ContDiff ℝ ∞ f) :
    Variational Ω P (mass Ω) (plateEnergy Ω α) 2 (a d) B ↔
      principalLaw Ω P (plateEnergy Ω α) 2 B := by
  rw [variational_iff_closed (by decide : 1 ≤ 2)]
  exact and_iff_right (fun E => Plate.bounded hΩ E ha hb hP .closed)

theorem higher_iff (hΩ : Domain Ω) : HigherB Ω ↔ HigherLaws Ω := by
  apply and_congr
  · refine forall_congr' fun m => forall_congr' fun hm => ?_
    rw [variational_iff_closed hm]
    exact and_iff_right (fun E => Clamped.bounded hΩ hm .closed E)
  · refine forall_congr' fun α => forall_congr' fun ha => forall_congr' fun hb => ?_
    exact and_congr (plate_iff hΩ ha hb fun _ h => h.1)
      (and_congr (plate_iff hΩ ha hb fun _ h => h.1) (plate_iff hΩ ha hb fun _ h => h))

end Weyl.Systems
