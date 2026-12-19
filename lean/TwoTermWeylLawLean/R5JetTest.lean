module
public import TwoTermWeylLawLean.R5Jacobi

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Jet
open Variation
open scoped RealInnerProductSpace
variable {d q j k : ℕ} {T : Trial d}

def Subcritical (q : ℕ) (T : Trial d) : Prop :=
  ∃ k ∈ Icc 1 q, ∃ m < d-1, ∃ L : Lines d →ₗ[ℝ] V m, ∃ c : ℕ → ℝ,
    (∀ i ∈ Icc 1 q, 0 ≤ c i) ∧ perimeter T q * (∑ a ∈ Finset.range q, c (a+1)) < 4 ∧
    ∀ x, L x = 0 → ∀ i ∈ Icc 1 q, i ≠ k → bending T i x ≤ c i * width T x i ^ 2

theorem Germs.not_subcritical (h : Germs q j T) (hj : 2 ≤ j) : ¬ Subcritical q T := by
  rintro ⟨k,hk,m,hm,L,c,hn,hc,hb⟩
  exact hc.not_ge (h.curvature hj hk hm L c hn hb)

/-- To exclude arbitrary order it suffices to rule out high curvature
at one finite order. No sign condition is imposed at the deleted vertex. -/
theorem failure_of_subcritical
    (h : ∀ T : Trial d, Germs q (j+2) T → Subcritical q T) :
    (failures d q).Nonempty := by
  by_contra hn
  obtain ⟨T,ht⟩ := Infinite.trials hn
  exact (ht j).1.not_subcritical (by omega) (h _ (ht j).1)


end Weyl.Jet
