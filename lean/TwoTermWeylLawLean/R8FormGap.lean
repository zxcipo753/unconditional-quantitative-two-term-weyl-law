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

def formGap (Ω : Set (V d)) (R : Wall → ℝ → ℝ) (p : ℕ) (w : Wall) (co : Bool) :=
  let r : ℝ := Nat.choose (if co then d-1 else d) p
  Gap Ω (formCount (p:=p) Ω w co) (fun t => r * R w t)
    (fun t => forms w d p co t - r * scalar w d t)

theorem form_gap (hΩ : Domain Ω) (hR : reference Ω R) (w : Wall) (co : Bool)
    (hp : p ≤ if co then d-1 else d) :
    formGap Ω R p w co ↔
      PositiveLaw Ω (hodgeMode (p:=p) Ω w co) (formPair Ω) 1
        (Nat.choose (if co then d-1 else d) p * a d)
        (w.sign * diffChoose (if co then d-2 else d-1) p * b d) := by
  have ha : 0 < a d := div_pos (div_pos (by positivity)
    (Real.Gamma_pos_of_pos (by positivity))) (by positivity)
  rw [positive_count hΩ (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hp)) ha)]
  exact gap_iff (multiple (hR w) _) ((forms_limit hΩ.1 w p co).sub
    ((scalar_limit hΩ.1 w).const_mul _))

def FormGaps (Ω : Set (V d)) (R : Wall → ℝ → ℝ) :=
  (∀ p, p ≤ d → ∀ w, formGap Ω R p w false) ∧
  ∀ p, 0 < p → p < d → ∀ w, formGap Ω R p w true

theorem forms_iff (hΩ : Domain Ω) (hR : reference Ω R) :
    FormGaps Ω R ↔ FormMeans Ω := by
  rw [form_means hΩ]
  refine and_congr (forall_congr' fun p => forall_congr' fun hp => forall_congr' fun w =>
    form_gap hΩ hR w false (p:=p) hp) ?_
  exact forall_congr' fun p => forall_congr' fun _ => forall_congr' fun hp =>
    forall_congr' fun w => form_gap hΩ hR w true (p:=p) (show p ≤ d-1 by omega)

end Weyl.Phase
