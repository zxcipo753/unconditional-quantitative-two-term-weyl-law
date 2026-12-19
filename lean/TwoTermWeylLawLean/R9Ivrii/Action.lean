module
public import TwoTermWeylLawLean.R9Ivrii.FormalData
import Mathlib.Tactic.Ring

/-! ## The optical action, §1.2 and §18.2 -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {g : Motion n}

theorem Graph.admissible {G : Graph n} {p : V n} (h : G.Incident p) :
    HasSubst (G.arg p) :=
  hasSubst_of_constantCoeff_zero h.1

theorem Motion.rotate_dot (g : Motion n) (x y : V n) :
    g.rotate x ⬝ᵥ g.rotate y = x ⬝ᵥ y := by
  let A : Matrix (Axis n) (Axis n) (R n) := g.O.map C
  have hA : A.transpose * A = 1 := by
    change (g.O.transpose.map C) * (g.O.map C) = _
    rw [← Matrix.map_mul, g.orthogonal, Matrix.map_one _ (map_zero _) (map_one _)]
  change A.mulVec x ⬝ᵥ A.mulVec y = _
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hA,
    Matrix.one_mulVec, dotProduct_comm]

theorem Valid.prefix {r : ℕ} (h : Valid q P) (hr : r ≤ q) : Valid r P where
  full := h.full
  unit i hi := h.unit i (hi.trans hr)
  line i hi := h.line i (hi.trans_le hr)
  incidence i hi := h.incidence i (hi.trans_le hr)
  transverse i hi := h.transverse i (hi.trans_le hr)
  reflection i hi := h.reflection i (hi.trans_le hr)

/-- Open-path telescoping includes the arbitrary initial anchor. -/
theorem Valid.telescope (h : Valid q P) :
    (∑ i ∈ Finset.range q, (P.u i - P.u (i+1)) ⬝ᵥ P.p (i+1)) =
    (∑ i ∈ Finset.range q, P.travel i) + P.u 0 ⬝ᵥ P.p 0 - P.u q ⬝ᵥ P.p q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hf : P.u q ⬝ᵥ P.p (q+1) = P.u q ⬝ᵥ P.p q + P.travel q := by
      rw [h.line q (Nat.lt_succ_self _), dotProduct_add, dotProduct_smul,
        h.unit q (Nat.le_succ _), smul_eq_mul, mul_one]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (h.prefix (Nat.le_succ _)),
      sub_dotProduct, hf]
    ring

theorem signed_action (h : Valid q P) (hu : g.rotate (P.u q) = P.u 0)
    {s : R n} (hp : P.p 0 = g.rotate (P.p q) + g.shift + s • P.u 0) :
    action q P g = (∑ i ∈ Finset.range q, P.travel i) + s := by
  have ho : P.u 0 ⬝ᵥ g.rotate (P.p q) = P.u q ⬝ᵥ P.p q := by
    rw [← hu, g.rotate_dot]
  rw [action, h.telescope, hp, dotProduct_add, dotProduct_add, dotProduct_smul,
    h.unit 0 (Nat.zero_le _), smul_eq_mul, mul_one, ho, hu]
  ring

def identityMotion (n : ℕ) : Motion n := ⟨1, by simp, 0⟩

@[simp] theorem identity_rotate (x : V n) : (identityMotion n).rotate x = x := by
  unfold Motion.rotate identityMotion
  simp only [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

@[simp] theorem identity_shift : (identityMotion n).shift = 0 := by
  funext i
  exact map_zero _

/-- One cycle based at a collision, including the flight back to that collision. -/
theorem cyclic_action (h : Valid q P) (hu : P.u q = P.u 0) (hp : P.p q = P.p 0) :
    action q P (identityMotion n) = ∑ i ∈ Finset.range q, P.travel i := by
  rw [action, h.telescope, hu, hp, identity_shift, dotProduct_zero]
  ring

theorem cyclic_positive (h : Valid q P) (hq : 0 < q)
    (hu : P.u q = P.u 0) (hp : P.p q = P.p 0)
    (ht : ∀ i < q, 0 < constantCoeff (P.travel i)) :
    0 < constantCoeff (action q P (identityMotion n)) := by
  rw [cyclic_action h hu hp, map_sum]
  exact Finset.sum_pos (fun i hi => ht i (Finset.mem_range.mp hi))
    ⟨0, Finset.mem_range.mpr hq⟩

/-- The deduction from B is conditional only in this lemma. It does not
supply the obstruction for general paths. -/
theorem no_positive_formal_cycle (hB : TheoremB) (hn : 1 ≤ n)
    (h : Valid q P) (hq : 0 < q) (hu : P.u q = P.u 0) (hp : P.p q = P.p 0)
    (ht : ∀ i < q, 0 < constantCoeff (P.travel i)) : False := by
  have hclose : IdentityOnLines q P (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using hu, 0, by simp [hp]⟩
  have hpos := cyclic_positive h hq hu hp ht
  rw [hB n hn q P _ h hclose, map_zero] at hpos
  exact (lt_irrefl _) hpos

end Ivrii.Formal
