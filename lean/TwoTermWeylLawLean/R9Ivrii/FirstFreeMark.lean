module
public import TwoTermWeylLawLean.R9Ivrii.AlgebraicPrefix

/-! ## The first nonalgebraic contact is free after any algebraic prefix -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem first_free_height (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hp : ∀ i < q, ¬ AlgebraicIndependent ℝ (P.p (i+1)))
    (ht : AlgebraicIndependent ℝ (P.p (q+1)))
    {k : Axis n} (hk : P.u q k ≠ 0) :
    let ι := algebraMap (R n) L
    Transcendental (pathField ℝ ι c q P).toSubfield (ι (P.p (q+1) k)) := by
  intro ι hdep
  have hq := Nat.lt_succ_self q
  have hf : Full (P.p (q+1)) (P.u q) := by
    rw [h.line q hq]
    exact (h.full_at q hq.le).shift _
  obtain ⟨a,b,hb,hl,hj⟩ := hf
  have hy := (individual_criterion L (h.unit q hq.le) (h.incidence q hq)
    (h.transverse q hq) hb hl hj).mpr ht
  obtain ⟨hM,hF⟩ := algebraic_transport L h he ha hc hb hl hj
    (algebraic_prefix L (h.prefix (Nat.le_succ q)) he ha hc hp)
  apply hy
  apply (hM _).mpr
  apply (hF _).mp
  let F := (pathField ℝ ι c q P).toSubfield
  let E := (P.graph q).markField ι F (P.p (q+1))
  let _ : FiniteDimensional F E := (algebraic_step L h he ha hc hk hdep).2
  exact algebraic_in_field (E := E) (IntermediateField.subset_adjoin _ _
    (Or.inl ⟨a none,rfl⟩))

theorem first_free_incidence (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p (q+1) (a (some i)) = b (.inr i) + b (.inl i) * P.p (q+1) (a none))
    (hj : (Matrix.of fun i j => constantCoeff (pderiv j (b i))).det ≠ 0) 
    (hp : ∀ i < q, ¬ AlgebraicIndependent ℝ (P.p (i+1)))
    (ht : AlgebraicIndependent ℝ (P.p (q+1))) :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c q P).toSubfield
    let K := (lineField ℝ ι b).toSubfield
    let H := (P.graph q).markField ι K (P.p (q+1))
    ∃ hle : K ≤ F, (overBase hle).LinearDisjoint H ∧
      Function.Injective ((overBase hle).toSubalgebra.mulMap H.toSubalgebra) := by
  have hk : P.u q (a none) ≠ 0 := fun hz => hb (by rw [hz,map_zero])
  exact free_incidence L h he ha hc hb hl hj (first_free_height L h he ha hc hp ht hk)

theorem dependent_end_predecessor (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    {k : Axis n} (hk : P.u q k ≠ 0)
    (ht : AlgebraicIndependent ℝ (P.p (q+1))) :
    let ι := algebraMap (R n) L
    IsAlgebraic (pathField ℝ ι c q P).toSubfield (ι (P.p (q+1) k)) →
      ∃ i < q, AlgebraicIndependent ℝ (P.p (i+1)) := by
  intro ι hdep
  by_contra! hp
  exact first_free_height L h he ha hc hp ht hk hdep

end Ivrii.Formal
