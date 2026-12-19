module

public import TwoTermWeylLawLean.R9Ivrii.FourFields
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Changing the initial reflection of a signed word with closing motion -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open MvPowerSeries

variable {n q : ℕ} {P : Path n} {g : Motion n}

/-- The first contact is moved across the closing isometry to become the last.
The new anchor is the former first contact. -/
def Path.cycle (P : Path n) (q : ℕ) (g : Motion n) (s : R n) : Path n where
  p i := if i ≤ q then P.p (i+1) else g.inverse.apply (P.p 1)
  u i := if i ≤ q then P.u (i+1) else g.inverse.rotate (P.u 1)
  travel i := if i < q then P.travel (i+1) else s + P.travel 0
  graph i := if i < q then P.graph (i+1) else (P.graph 0).transform g.inverse

theorem Valid.cycle (h : Valid (q+1) P) (hu : g.rotate (P.u (q+1)) = P.u 0)
    {s : R n} (hp : P.p 0 = g.apply (P.p (q+1)) + s • P.u 0) :
    Valid (q+1) (P.cycle q g s) := by
  have h0 : 0 < q+1 := Nat.succ_pos _
  have hu' : P.u (q+1) = g.inverse.rotate (P.u 0) := by rw [← hu,g.undo]
  have hf : Full (P.p 1) (P.u 0) := by rw [h.line 0 h0]; exact h.full.shift _
  obtain ⟨a,ha,he⟩ := (P.graph 0).transform_normal_prop g.inverse hf
    (h.unit 0 h0.le) (h.incidence 0 h0) (h.transverse 0 h0)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [Path.cycle] using h.full_at 1 h0
  · intro i hi
    simp only [Path.cycle]
    split
    · exact h.unit _ (by omega)
    · rw [Motion.rotate_dot,h.unit 1 h0]
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · simpa only [Path.cycle, hlt, hlt.le, show i+1 ≤ q from hlt, ite_true] using
        h.line (i+1) (by omega)
    simp only [Path.cycle, Nat.not_succ_le_self, le_refl, lt_self_iff_false, ite_false, ite_true]
    rw [h.line 0 h0, hp, g.inverse.apply_add_smul, g.inverse.apply_add_smul, g.inverse_apply,
      ← hu', add_smul, add_assoc]
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · simp only [Path.cycle, hlt, show i+1 ≤ q from hlt, ite_true]
      exact h.incidence _ (by omega)
    simp only [Path.cycle, lt_self_iff_false, Nat.not_succ_le_self, ite_false]
    exact (P.graph 0).transform_incident g.inverse (h.incidence 0 h0)
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · simp only [Path.cycle, hlt, hlt.le, show i+1 ≤ q from hlt, ite_true]
      exact h.transverse _ (by omega)
    simp only [Path.cycle, lt_self_iff_false, Nat.not_succ_le_self, le_refl, ite_false, ite_true]
    rw [he,hu',dotProduct_smul,smul_eq_mul,Motion.rotate_dot,map_mul]
    exact mul_ne_zero ha (h.transverse 0 h0)
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · simp only [Path.cycle, hlt, hlt.le, show i+1 ≤ q from hlt, ite_true]
      exact h.reflection _ (by omega)
    simp only [Path.cycle, lt_self_iff_false, Nat.not_succ_le_self, le_refl, ite_false, ite_true]
    rw [he,hu',smul_dotProduct,dotProduct_smul,dotProduct_smul, Motion.rotate_dot,
      Motion.rotate_dot, ← Motion.rotate_sub,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_smul]
    have href := congrArg (fun v => (a*a) • g.inverse.rotate v) (h.reflection 0 h0)
    simp only [Motion.rotate_smul, smul_smul] at href
    convert href using 2 <;> ring

theorem cycle_identity (P : Path n) (q : ℕ) (g : Motion n) (s : R n) :
    IdentityOnLines (q+1) (P.cycle q g s) g :=
  ⟨by simp [Path.cycle,Motion.rotate_undo_right],0,by
    change (P.cycle q g s).p 0 = g.apply ((P.cycle q g s).p (q+1)) + _
    simp [Path.cycle,Motion.apply_inverse]⟩

theorem cycle_action (h : Valid (q+1) P) (hu : g.rotate (P.u (q+1)) = P.u 0)
    {s : R n} (hp : P.p 0 = g.apply (P.p (q+1)) + s • P.u 0) :
    action (q+1) (P.cycle q g s) g = action (q+1) P g := by
  have hc := cycle_identity P q g s
  have hp' : (P.cycle q g s).p 0 = g.apply ((P.cycle q g s).p (q+1)) +
      (0 : R n) • (P.cycle q g s).u 0 := by simp [Path.cycle,Motion.apply_inverse]
  rw [signed_action (h.cycle hu hp) hc.1 hp', signed_action h hu hp,
    Finset.sum_range_succ, Finset.sum_range_succ' P.travel]
  have he : ∑ i ∈ Finset.range q, (P.cycle q g s).travel i =
      ∑ i ∈ Finset.range q, P.travel (i+1) :=
    Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  rw [he, show (P.cycle q g s).travel q = s + P.travel 0 from ite_eq_right (lt_irrefl _)]
  abel

end Ivrii.Formal
