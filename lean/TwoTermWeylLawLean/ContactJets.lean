module

public import TwoTermWeylLawLean.ContactRank
public import TwoTermWeylLawLean.TrialRepeat

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {q : ℕ} {T : Trial d}

/-- Differential hypotheses in the incoming coordinates. They do not
include a rank condition at any vertex. -/
structure Contacts (q : ℕ) (T : Trial d) : Prop where
  initial : Joint (fderiv ℝ (T.P 1) 0) (fderiv ℝ (T.u 0) 0)
  unit : ∀ i ≤ q, ⟪T.u i 0,T.u i 0⟫ = 1
  velocity : ∀ i ≤ q, ∀ x, ⟪fderiv ℝ (T.u i) 0 x,T.u i 0⟫ = 0
  wall : ∀ i ∈ Icc 1 q, ∀ x, ⟪T.jump i 0,fderiv ℝ (T.P i) 0 x⟫ = 0
  turn : ∀ i ∈ Icc 1 q, T.jump i 0 ≠ 0
  symmetric : ∀ i ∈ Icc 1 q, ∀ x y,
    ⟪fderiv ℝ (T.u (i-1)) 0 x - fderiv ℝ (T.u i) 0 x,fderiv ℝ (T.P i) 0 y⟫ =
    ⟪fderiv ℝ (T.u (i-1)) 0 y - fderiv ℝ (T.u i) 0 y,fderiv ℝ (T.P i) 0 x⟫
  flight : ∀ i ∈ Ico 1 q, ∀ x, ∃ a : ℝ, fderiv ℝ (T.P (i+1)) 0 x =
    fderiv ℝ (T.P i) 0 x + (T.l i 0 • fderiv ℝ (T.u i) 0 x + a • T.u i 0)

theorem Contacts.transverse (h : Contacts q T) (i : ℕ) (hi : i ∈ Icc 1 q) :
    ⟪T.jump i 0,T.u (i-1) 0⟫ ≠ 0 ∧ ⟪T.jump i 0,T.u i 0⟫ ≠ 0 := by
  have ht := real_inner_self_pos.mpr (h.turn i hi)
  have h₁ := h.unit (i-1) ((Nat.sub_le _ _).trans hi.2)
  have h₂ := h.unit i hi.2
  simp only [Trial.jump,inner_sub_left,inner_sub_right,real_inner_comm (T.u (i-1) 0) (T.u i 0),
    h₁,h₂] at ht ⊢
  constructor <;> linarith

theorem Contacts.joint (h : Contacts q T) (i : ℕ) (hi : i ∈ Icc 1 q) :
    Joint (fderiv ℝ (T.P i) 0) (fderiv ℝ (T.u (i-1)) 0) := by
  induction i with
  | zero => exact (Nat.not_succ_le_zero _ hi.1).elim
  | succ i ih =>
    by_cases h0 : i = 0
    · subst i
      exact h.initial
    have hm : i ∈ Icc 1 q := ⟨by omega,(Nat.le_succ _).trans hi.2⟩
    have hj := (ih hm).bounce (h.wall _ hm) (h.velocity _ ((Nat.sub_le i 1).trans hm.2))
      (h.transverse i hm).1 (h.symmetric i hm)
    rw [Nat.succ_sub_one]
    exact hj.drift (h.wall _ hm) (h.transverse i hm).2 (h.flight i ⟨hm.1,hi.2⟩)

theorem Contacts.rank (h : Contacts q T) (i : ℕ) (hi : i ∈ Icc 1 q) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (T.P i) 0).toLinearMap) = d-1 := by
  have hv : T.u (i-1) 0 ≠ 0 := by
    intro he
    have hn := h.unit (i-1) ((Nat.sub_le _ _).trans hi.2)
    simp [he] at hn
  exact (h.joint i hi).rank (h.turn i hi) hv (h.wall i hi)
    (h.velocity _ ((Nat.sub_le _ _).trans hi.2))

theorem incoming_injective {U P : Lines d → V d} {a b : Lines d → V (d-1)}
    (hj : 1 ≤ j) (hu : ContDiffAt ℝ ∞ U 0) (hp : ContDiffAt ℝ ∞ P 0)
    (ha : ContDiffAt ℝ ∞ a 0) (hb : ContDiffAt ℝ ∞ b 0)
    (hs : same j (fun s => dropLast (U s)) (fun s => last (U s) • a s))
    (ht : same j (fun s => dropLast (P s)) (fun s => b s + last (P s) • a s))
    (hz : last (U 0) ≠ 0)
    (hi : Function.Bijective (fderiv ℝ (fun s => (a s,b s)) 0)) :
    Joint (fderiv ℝ P 0) (fderiv ℝ U 0) := by
  intro x hP hU
  have h₁ := TestD.of_diff (hu.differentiableAt (by simp)) x
  have h₂ := TestD.of_diff (hp.differentiableAt (by simp)) x
  have h₃ := TestD.of_diff (ha.differentiableAt (by simp)) x
  have h₄ := TestD.of_diff (hb.differentiableAt (by simp)) x
  have he := hs.test hj (drop_test h₁) ((last_test h₁).smul h₃)
  rw [hU,map_zero,map_zero,zero_smul,add_zero] at he
  have hx := (smul_eq_zero.mp he.symm).resolve_left hz
  have hy := ht.test hj (drop_test h₂) (h₄.add ((last_test h₂).smul h₃))
  rw [hP,map_zero,map_zero,zero_smul,hx,smul_zero,add_zero,add_zero] at hy
  apply hi.1
  rw [map_zero,((ha.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hb.differentiableAt (by simp)).hasFDerivAt).fderiv]
  exact Prod.ext hx hy.symm

end Jet
end Weyl
