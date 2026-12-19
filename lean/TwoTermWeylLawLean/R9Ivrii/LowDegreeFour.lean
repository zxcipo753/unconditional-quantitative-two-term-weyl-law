module
public import TwoTermWeylLawLean.R9Ivrii.SignedCycle
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Four reflections with two arbitrary contacts of degree at most three -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open MvPolynomial NullArc

variable {n : ℕ} {p : V n} {P : Path n} {g : Motion n}

def LowDegree (p : V n) : Prop :=
  ∃ F : MvPolynomial (Axis n) ℝ, F ≠ 0 ∧ aeval p F = 0 ∧ F.totalDegree ≤ 3

theorem LowDegree.light (h : LowDegree p) : LightMark p := by
  obtain ⟨F,hn,hz,hd⟩ := h
  induction F using WellFounded.induction (measure (fun F : MvPolynomial (Axis n) ℝ =>
      F.totalDegree)).wf with
  | h F ih =>
    by_cases hg : gradient F p = 0
    · by_cases hp : ∀ i, pderiv i F = 0
      · rw [constant_of_partials_zero F hp, aeval_C] at hz
        exact (hn (by rw [constant_of_partials_zero F hp,
          (algebraMap ℝ (R n)).injective (hz.trans (map_zero _).symm),map_zero])).elim
      push Not at hp
      obtain ⟨i,hi⟩ := hp
      exact ih _ (partial_degree_lt hi) hi (congrFun hg i) ((partial_degree_lt hi).le.trans hd)
    · exact .inr ⟨F,hz,hg,.inr hd⟩

def Motion.affinePoly (g : Motion n) (i : Axis n) : MvPolynomial (Axis n) ℝ :=
  (∑ j : Axis n, C (g.O i j) * X j) + C (g.t i)

lemma Motion.affinePoly_deg (g : Motion n) (i : Axis n) : (g.affinePoly i).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (totalDegree_finsetSum_le ?_) (by simp))
  exact fun j _ => (totalDegree_mul _ _).trans (by simp)

theorem Motion.degree_aeval (g : Motion n) (F : MvPolynomial (Axis n) ℝ) :
    (aeval g.affinePoly F).totalDegree ≤ F.totalDegree := by
  nth_rw 1 [F.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [aeval_monomial, ← C_eq_algebraMap]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (g.affinePoly_deg j)).trans
      (Nat.mul_one _).le)).trans (le_totalDegree hs))

theorem Motion.aeval_injective (g : Motion n) : Function.Injective (aeval (R := ℝ) g.affinePoly) := by
  intro F G h
  apply MvPolynomial.funext
  intro x
  let y := g.O.transpose.mulVec (x - g.t)
  have hy : g.O.mulVec y + g.t = x := by
    rw [show g.O.mulVec y = _ from Matrix.mulVec_mulVec (x - g.t) g.O g.O.transpose,
      mul_eq_one_comm.mp g.orthogonal, Matrix.one_mulVec,sub_add_cancel]
  have he : (aeval y : MvPolynomial (Axis n) ℝ →ₐ[ℝ] ℝ) ∘ g.affinePoly = x := by
    rw [← hy]
    funext i
    simp [Motion.affinePoly,Matrix.mulVec,dotProduct]
  have hh := congrArg (aeval y : MvPolynomial (Axis n) ℝ →ₐ[ℝ] ℝ) h
  rw [algHom_aeval_eq,algHom_aeval_eq,he] at hh
  exact hh

theorem LowDegree.inverse (h : LowDegree p) (g : Motion n) : LowDegree (g.inverse.apply p) := by
  obtain ⟨F,hn,hz,hd⟩ := h
  refine ⟨aeval g.affinePoly F, (map_ne_zero_iff _ g.aeval_injective).mpr hn, ?_,
    (g.degree_aeval F).trans hd⟩
  have he : (aeval (g.inverse.apply p) : MvPolynomial (Axis n) ℝ →ₐ[ℝ] R n) ∘ g.affinePoly = p := by
    have h1 (w : V n) : (aeval w : MvPolynomial (Axis n) ℝ →ₐ[ℝ] R n) ∘ g.affinePoly =
        g.apply w := by
      funext i
      simp [Motion.affinePoly,Motion.apply,Motion.rotate,Motion.shift,Matrix.mulVec,dotProduct,
        MvPowerSeries.c_eq_algebraMap]
    rw [h1,g.apply_inverse]
  rw [algHom_aeval_eq,he,hz]

theorem formal_four_outer (hn : 1 ≤ n) (h : Valid 4 P) (hi : IdentityOnLines 4 P g)
    (h0 : LowDegree (P.p 1)) (h3 : LightMark (P.p 4)) : action 4 P g = 0 := by
  obtain ⟨s,hp⟩ := hi.2
  rw [← cycle_action (q := 3) h hi.1 hp]
  exact formal_four_rear hn (h.cycle hi.1 hp) (cycle_identity _ _ _ _) h3 (h0.inverse g).light

/-- No assumptions on the degrees, separations, or algebraicity of the other two contacts. -/
theorem formal_four_low_pair (hn : 1 ≤ n) (h : Valid 4 P) (hi : IdentityOnLines 4 P g)
    {i j : ℕ} (hij : i < j) (hj : j < 4)
    (ha : LowDegree (P.p (i+1))) (hb : LowDegree (P.p (j+1))) : action 4 P g = 0 := by
  have hf : i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 0 ∧ j = 3 ∨
      i = 1 ∧ j = 2 ∨ i = 1 ∧ j = 3 ∨ i = 2 ∧ j = 3 := by omega
  rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact formal_four_front hn h hi ha.light hb.light
  · exact formal_four_ends hn h hi ha.light hb.light
  · exact formal_four_outer hn h hi ha hb.light
  · exact formal_four_interior hn h hi ha.light hb.light
  · exact formal_four_odd_ends hn h hi ha.light hb.light
  · exact formal_four_rear hn h hi ha.light hb.light

end Ivrii.Formal
