module
public import TwoTermWeylLawLean.R6ClampedLaw
public import TwoTermWeylLawLean.R6Laplace
public import TwoTermWeylLawLean.R5PlateGrowth

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

variable {α : ℝ}

def plateN (Ω : Set (V d)) (P : Func d → Prop) (α : ℝ) (c : Cut) (t : ℝ) : ℝ :=
  (sSup (dimensions P (mass Ω) (plateEnergy Ω α) c (t^4)) : ℕ)

theorem plate_dominates (hΩ : Domain Ω) (ha : -1 / ((d : ℝ) - 1) < α) (hb : α < 1)
    {P : Func d → Prop} (hp : ∀ f, P f → ContDiff ℝ ∞ f)
    (hc : ∀ f, clamped Ω 2 f → P f) (c : Cut) (t : ℝ) :
    clampN Ω 2 c t ≤ plateN Ω P α c t := by
  apply Nat.cast_le.mpr
  apply csSup_le_csSup' (Plate.bounded hΩ _ ha hb hp c)
  rintro n ⟨u,hu⟩
  refine ⟨u, fun z hz => ?_⟩
  obtain ⟨hf,hm,he⟩ := hu z hz
  refine ⟨hc _ hf,hm,?_⟩
  rw [plate_agreement hΩ hf]
  exact he

/-- A common sharp leading lower bound for all three plate spaces,
uniform over the entire admissible range of Poisson ratios. -/
theorem plate_floor (hΩ : Domain Ω) {b : ℝ} (hb : b < a d * vol Ω) (c : Cut) :
    ∀ᶠ t : ℝ in atTop, ∀ α : ℝ, -1 / ((d : ℝ) - 1) < α → α < 1 →
      let P := fun (g : Func d → Prop) =>
        b < plateN Ω (fun f => ContDiff ℝ ∞ f ∧ g f) α c t / t^d
      P (fun f => ∀ y ∈ frontier Ω, f y = 0) ∧
      P (fun f => ∀ y ∈ frontier Ω, fderiv ℝ f y (normal Ω y) = 0) ∧
      b < plateN Ω (fun f => ContDiff ℝ ∞ f) α c t / t^d := by
  filter_upwards [(clamped_limit hΩ (by decide : 1 ≤ 2) c).eventually (lt_mem_nhds hb),
    eventually_gt_atTop 0] with t ht hp
  intro α ha ha' P
  have hh {Q : Func d → Prop} (h₁ : ∀ f, Q f → ContDiff ℝ ∞ f)
      (h₂ : ∀ f, clamped Ω 2 f → Q f) : b < plateN Ω Q α c t / t^d :=
    ht.trans_le (div_le_div_of_nonneg_right (plate_dominates hΩ ha ha' h₁ h₂ c t) (by positivity))
  exact ⟨hh (fun _ h => h.1) (fun _ h => ⟨h.1,Clamped.wall h (by decide)⟩),
    hh (fun _ h => h.1) (fun _ h => ⟨h.1,normal_zero h⟩),
    hh (fun _ h => h) (fun _ h => h.1)⟩

end Weyl.Packets
