module
public import TwoTermWeylLawLean.R9Ivrii.MixedCut

/-! ## A zero-action theorem for mixed optical words and two necessary obstructions

Any number of free contacts can be interleaved with algebraic contacts
satisfying the degree test. If a line identity has nonzero action, then
some earlier contact has a circular degree drop or is an individually
nonalgebraic contact already rational over an earlier nonalgebraic mark
and the rest of its prefix. -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal

open NullArc
variable {n q r : ℕ} {P : Path n} {g : Motion n} {e : Axes n} {c : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem formal_mixed_tail (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (h0 : Start P e c) (hr : r ≤ q)
    (hc : ∀ i < r, Passable L c P i (e none))
    (hf : ∀ i, r ≤ i → i < q → PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    action (q+1) P g = 0 := by
  by_contra hne
  have hv := h.prefix (Nat.le_succ q)
  exact h0.mixed_exclude hn (hv.prefix hr) hc
    (strip_nonalgebraic_orientation L hv h0.first h0.chart h0.jac hr hf
      (orientation_at_cut L hn h hi hne h0))

theorem formal_free_degree_prefix (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (h0 : Start P e c)
    (hc : ∀ i < q, Passable L c P i (e none)) : action (q+1) P g = 0 :=
  formal_mixed_tail L hn h hi h0 le_rfl hc (fun _ _ _ => by omega)

def CircularDrop (c : Vars n → R n) (P : Path n) (i : ℕ) (k : Axis n) : Prop :=
  (¬ AlgebraicIndependent ℝ (P.p (i+1))) ∧
  ∀ F : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval (P.p (i+1)) F = 0 →
    gradient F (P.p (i+1)) ≠ 0 →
    radial (n+1) ∣ topForm F ∧ 2 * heightDegree L c P i k ≤ F.totalDegree

def DependentReturn (c : Vars n → R n) (P : Path n) (i : ℕ) : Prop :=
  AlgebraicIndependent ℝ (P.p (i+1)) ∧ cut L c P (i+1) = cut L c P i ∧
    ∃ j < i, AlgebraicIndependent ℝ (P.p (j+1))

theorem failed_step (h : Valid (q+1) P) (h0 : Start P e c) {k : Axis n}
    (hf : ¬ Passable L c P q k) :
    CircularDrop L c P q k ∨ DependentReturn L c P q := by
  by_cases he : AlgebraicIndependent ℝ (P.p (q+1))
  · right
    have hn : ¬ FreeCut L c P q := fun hc => hf (Or.inl hc)
    obtain ⟨a,_,ha,_,_⟩ := h.full_at q (Nat.le_succ _)
    have hk : P.u q (a none) ≠ 0 := fun hz => ha (by rw [hz,map_zero])
    refine ⟨he,nonalgebraic_dependent_step L h h0.first h0.chart h0.jac he hk ?_,?_⟩
    · by_contra ht
      exact hn ⟨_,ht⟩
    · by_contra! hp
      exact hn (h0.first_free h hp he)
  · left
    refine ⟨he,fun F hz hd => ⟨?_,?_⟩⟩
    · by_contra hF
      exact hf (Or.inr ⟨F,hz,hd,Or.inl hF⟩)
    · exact le_of_not_gt fun hF => hf (Or.inr ⟨F,hz,hd,Or.inr hF⟩)

theorem mixed_obstruction (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hne : action (q+1) P g ≠ 0) (h0 : Start P e c)
    (hr : r ≤ q)
    (hf : ∀ i, r ≤ i → i < q → PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    ∃ i < r, CircularDrop L c P i (e none) ∨ DependentReturn L c P i := by
  have hc : ¬ ∀ i < r, Passable L c P i (e none) :=
    fun hm => hne (formal_mixed_tail L hn h hi h0 hr hm hf)
  push Not at hc
  obtain ⟨i,hj,hbad⟩ := hc
  exact ⟨i,hj,failed_step L (h.prefix (by omega : i+1 ≤ q+1)) h0 hbad⟩

end Ivrii.Formal
