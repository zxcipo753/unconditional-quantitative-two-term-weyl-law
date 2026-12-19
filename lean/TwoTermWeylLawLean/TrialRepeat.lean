module

public import TwoTermWeylLawLean.TrialTruncation

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {q r i : ℕ} {T : Trial d}

def slot (q i : ℕ) := (i-1) % q + 1

theorem slot_mem (hq : 1 ≤ q) (i : ℕ) : slot q i ∈ Icc 1 q :=
  ⟨by unfold slot; omega,Nat.mod_lt _ hq⟩

theorem residue (hq : 1 ≤ q) (hi : 1 ≤ i) :
    i % q = if slot q i = q then 0 else slot q i := by
  have hm : i % q = slot q i % q := by
    unfold slot
    rw [Nat.mod_add_mod,Nat.sub_add_cancel hi]
  rw [hm]
  split
  · rename_i he
    rw [he,Nat.mod_self]
  · have hh := (slot_mem hq i).2
    exact Nat.mod_eq_of_lt (by omega)

theorem next_slot (hq : 1 ≤ q) (hr : q ∣ r) (hi : 1 ≤ i) :
    slot q (if i = r then 1 else i+1) = if slot q i = q then 1 else slot q i + 1 := by
  have he : slot q (if i = r then 1 else i+1) = i % q + 1 := by
    by_cases hit : i = r
    · rw [ite_eq_left hit,hit,Nat.mod_eq_zero_of_dvd hr]
      simp [slot]
    · rw [ite_eq_right hit,slot,Nat.add_sub_cancel]
  rw [he,residue hq hi]
  split <;> rfl

def repeated (T : Trial d) (q : ℕ) : Trial d where
  a := T.a
  b := T.b
  u i := T.u (i % q)
  P i := T.P (slot q i)
  l i := T.l (slot q i)

theorem Valid.repeat_u (h : Valid q j T) (hq : 1 ≤ q) (hi : 1 ≤ i) :
    Match j ((repeated T q).u i) (T.u (slot q i)) := by
  change Match j (T.u (i % q)) _
  rw [residue hq hi]
  split
  · rename_i he
    rw [he]
    exact Match.symm ⟨h.u q le_rfl,h.u 0 (Nat.zero_le _),h.close⟩
  · exact Match.refl (h.u _ (slot_mem hq i).2)

theorem Valid.repeat_jump (h : Valid q j T) (hq : 1 ≤ q) (hi : 1 ≤ i) :
    Match j ((repeated T q).jump i) (T.jump (slot q i)) := by
  have hp : (repeated T q).u (i-1) = T.u (slot q i - 1) := by
    simp [repeated,slot]
  unfold Trial.jump
  rw [hp]
  exact (Match.refl (h.u _ ((Nat.sub_le _ _).trans (slot_mem hq i).2))).sub (h.repeat_u hq hi)

theorem Valid.repeat (h : Valid q j T) (hq : 1 ≤ q) (hr : q ∣ r) :
    Valid r j (repeated T q) := by
  have hp : (repeated T q).P 1 = T.P 1 := by simp [repeated,slot]
  have hu : (repeated T q).u 0 = T.u 0 := by simp [repeated]
  refine ⟨h.a,h.b,fun i _ => h.u _ (Nat.mod_lt i hq).le,
    fun i _ => h.P _ (slot_mem hq i),fun i _ => h.l _ (slot_mem hq i),
    fun i _ => h.unit _ (Nat.mod_lt i hq).le,?_,?_,?_,?_,h.invertible,?_,?_,
    fun i _ => h.pos _ (slot_mem hq i),?_,fun i _ => h.rank _ (slot_mem hq i)⟩
  · have he : (repeated T q).u r = (repeated T q).u 0 := by
      simp [repeated,Nat.mod_eq_zero_of_dvd hr]
    rw [he]
    exact ⟨rfl,fun _ _ => rfl⟩
  · rw [hu]
    exact h.angle
  · rw [hp]
    exact h.base
  · rw [hu]
    exact h.nz
  · intro i hi
    have hh := slot_mem hq i
    have he : (repeated T q).P (if i = r then 1 else i+1) =
        T.P (if slot q i = q then 1 else slot q i + 1) := congrArg T.P (next_slot hq hr hi.1)
    rw [he]
    exact (h.edge _ hh).trans ((Match.refl (j := j) (h.l _ hh)).smul
      (h.repeat_u hq hi.1).symm).eqs
  · intro i hi a
    have hh := slot_mem hq i
    have hD : ContDiffAt ℝ ∞ (fun s => fderiv ℝ (T.P (slot q i)) s (axis a)) 0 :=
      ((h.P _ hh).fderiv_right (by simp)).clm_apply contDiffAt_const
    exact (((h.repeat_jump hq hi.1).lower (Nat.sub_le j 1)).dot (Match.refl hD)).eqs.trans
      (h.normal _ hh a)
  · intro i hi
    rw [(h.repeat_jump hq hi.1).eqs.1]
    exact h.jump _ (slot_mem hq i)

theorem feasible.repeat (hf : feasible d q j) (hq : 1 ≤ q) (hj : 1 ≤ j) (hr : 1 ≤ r)
    (hd : q ∣ r) : feasible d r j := by
  obtain ⟨_,h⟩ := hf.smooth
  exact (h.repeat hq hd).feasible hr hj

theorem index_dvd_le (hq : 1 ≤ q) (hr : 1 ≤ r) (hd : q ∣ r)
    (hf : (failures d r).Nonempty) : index d q ≤ index d r := by
  have hi : index d r ∈ failures d r := Nat.sInf_mem hf
  exact Nat.sInf_le (s := failures d q) ⟨hi.1,fun h => hi.2 (h.repeat hq hi.1 hr hd)⟩

end Jet
end Weyl
