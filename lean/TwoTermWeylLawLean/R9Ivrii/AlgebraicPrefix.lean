module
public import TwoTermWeylLawLean.R9Ivrii.AlgebraicTransport

/-! ## Individually algebraic marks in a possibly mixed path -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem algebraic_contact (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hp : ¬ AlgebraicIndependent ℝ (P.p (q+1))) :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c q P).toSubfield
    FiniteDimensional F ((P.graph q).markField ι F (P.p (q+1))) ∧
      ∀ z : L, IsAlgebraic (pathField ℝ ι c (q+1) P).toSubfield z ↔ IsAlgebraic F z := by
  intro ι F
  have hq := Nat.lt_succ_self q
  have hf : Full (P.p (q+1)) (P.u q) := by
    rw [h.line q hq]
    exact (h.full_at q hq.le).shift _
  obtain ⟨a,b,hb,hl,hj⟩ := hf
  have hy : IsAlgebraic (lineField ℝ ι b).toSubfield (ι (P.p (q+1) (a none))) := by
    by_contra hy
    exact hp ((individual_criterion L (h.unit q hq.le) (h.incidence q hq)
      (h.transverse q hq) hb hl hj).mp hy)
  have hk : P.u q (a none) ≠ 0 := fun hz => hb (by rw [hz,map_zero])
  have hm := algebraic_mono (ray_field_le_prefix L h he ha hc hb hl hj) hy
  let E := (P.graph q).markField ι F (P.p (q+1))
  let _ : FiniteDimensional F E := (algebraic_step L h he ha hc hk hm).2
  refine ⟨inferInstance,?_⟩
  rw [path_succ]
  exact algebraic_over_subfield (K := F) (F := E.toSubfield)
    (fun _ hx => E.algebraMap_mem ⟨_,hx⟩) (fun _ hx => algebraic_in_field (E := E) hx)

theorem algebraic_prefix (h : Valid q P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hp : ∀ i < q, ¬ AlgebraicIndependent ℝ (P.p (i+1))) :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c q P).toSubfield
    let K := (lineField ℝ ι c).toSubfield
    ∀ x ∈ F, IsAlgebraic K x := by
  intro ι F K
  unfold F
  induction q with
  | zero =>
    rw [path_zero]
    exact fun x hx => isAlgebraic_algebraMap (A := L) (⟨_,hx⟩ : K)
  | succ q ih =>
    have ha' := ih (h.prefix (Nat.le_succ q)) (fun i hi => hp i (by omega))
    have hs := (algebraic_contact L h he ha hc (hp q (Nat.lt_succ_self q))).2
    intro x hx
    apply (algebraic_over_subfield (K := K) (F := (pathField ℝ ι c q P).toSubfield)
      (fun _ hy => line_le_path hy) ha' x).mp
    exact (hs x).mp (isAlgebraic_algebraMap (A := L)
      (⟨_,hx⟩ : (pathField ℝ ι c (q+1) P).toSubfield))

end Ivrii.Formal
