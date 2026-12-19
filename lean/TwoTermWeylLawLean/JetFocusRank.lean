module
public import TwoTermWeylLawLean.JetBalance

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Jet
open Variation
open scoped RealInnerProductSpace

variable {d q j k : ℕ} {T : Trial d}

def fixedContact (T : Trial d) (k : ℕ) :=
  LinearMap.ker (fderiv ℝ (T.P k) 0).toLinearMap

theorem Germs.fixed_dimension (h : Germs q j T) (hj : 2 ≤ j) (hk : k ∈ Icc 1 q) :
    Module.finrank ℝ (fixedContact T k) = d-1 := by
  have hr := (fderiv ℝ (T.P k) 0).toLinearMap.finrank_range_add_finrank_ker
  rw [(h.contacts (hk.1.trans hk.2) hj).rank k hk] at hr
  change d-1 + Module.finrank ℝ (fixedContact T k) = Module.finrank ℝ (V (2*(d-1))) at hr
  rw [finrank_euclideanSpace_fin] at hr
  omega

/-- After deleting any one contact, positive contributions at the remaining
contacts cannot all vanish on a subspace of codimension below d − 1. -/
theorem Germs.index_bound (h : Germs q j T) (hj : 2 ≤ j) (hk : k ∈ Icc 1 q)
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (L : Lines d →ₗ[ℝ] E)
    (hl : ∀ x, L x = 0 → ∀ i ∈ Icc 1 q, i ≠ k → bending T i x ≤ 0) :
    d-1 ≤ Module.finrank ℝ (LinearMap.range L) := by
  let A := L.rangeRestrict.comp (fixedContact T k).subtype
  have hi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hp : fderiv ℝ (T.P k) 0 x.val = 0 := x.property
    have hz : L x.val = 0 := congrArg Subtype.val hx
    apply Subtype.ext
    change x.val = 0
    by_contra hn
    apply (h.focusing hj hk hn hp).not_ge
    apply Finset.sum_nonpos
    intro i hi
    by_cases he : i+1 = k
    · rw [he,bending,hp,inner_zero_right]
    exact hl _ hz _ ⟨Nat.succ_pos _,Finset.mem_range.mp hi⟩ he
  exact (h.fixed_dimension hj hk).symm.trans_le (LinearMap.finrank_le_finrank_of_injective hi)

theorem Germs.other_focus (h : Germs q j T) (hd : 2 ≤ d) (hj : 2 ≤ j)
    (hk : k ∈ Icc 1 q) : ∃ i ∈ Icc 1 q, i ≠ k ∧ ∃ x, 0 < bending T i x := by
  by_contra! hn
  have hh := h.index_bound hj hk (0 : Lines d →ₗ[ℝ] ℝ) (fun x _ i hi he => hn i hi he x)
  rw [LinearMap.range_zero] at hh
  simp at hh
  omega

def Focused (q : ℕ) (T : Trial d) : Prop :=
  ∀ k ∈ Icc 1 q, ∀ (m : ℕ), m < d-1 → ∀ L : Lines d →ₗ[ℝ] V m,
    ∃ x, L x = 0 ∧ ∃ i ∈ Icc 1 q, i ≠ k ∧ 0 < bending T i x

theorem Germs.focused (h : Germs q j T) (hj : 2 ≤ j) : Focused q T := by
  intro k hk m hm L
  by_contra! hn
  have hh := (h.index_bound hj hk L hn).trans (Submodule.finrank_le _)
  rw [finrank_euclideanSpace_fin] at hh
  exact hm.not_ge hh

theorem failure_of_no_focus
    (h : ∀ T : Trial d, Germs q (j+2) T → ¬ Focused q T) :
    (failures d q).Nonempty := by
  by_contra hn
  obtain ⟨T,ht⟩ := Infinite.trials hn
  exact h (T j) (ht j).1 ((ht j).1.focused (by omega))

end Weyl.Jet
