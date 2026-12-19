module
public import TwoTermWeylLawLean.R9Ivrii.NonalgebraicRational

/-! ## Relative algebraic closedness at every individually nonalgebraic mark -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem nonalgebraic_step_closed (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (ht : AlgebraicIndependent ℝ (P.p (q+1))) :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c q P).toSubfield
    ∀ x ∈ pathField ℝ ι c (q+1) P, IsAlgebraic F x → x ∈ F := by
  intro ι F
  obtain ⟨a,b,hb,hl,hj⟩ := h.full_at q (Nat.le_succ q)
  by_cases hd : IsAlgebraic F (ι (P.p (q+1) (a none)))
  · have hm := nonalgebraic_height_rational L h he ha hb hl hj ht hd
    have hk : P.u q (a none) ≠ 0 := fun hz => hb (by rw [hz,map_zero])
    have heq := step_eq_of_height_mem L h he ha hc hk hm
    exact fun _ hx _ => heq.le hx
  · exact transcendental_step L h he ha hc hd

theorem nonalgebraic_dependent_step (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (ht : AlgebraicIndependent ℝ (P.p (q+1)))
    {k : Axis n} (hk : P.u q k ≠ 0) :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c q P).toSubfield
    IsAlgebraic F (ι (P.p (q+1) k)) → (pathField ℝ ι c (q+1) P).toSubfield = F := by
  intro ι F hd
  apply step_eq_of_height_mem L h he ha hc hk
  apply nonalgebraic_step_closed L h he ha hc ht _ _ hd
  exact (path_contains (K := ℝ) (ι := ι) (P := P)
    (fun r => ⟨r,phase_constants n L r⟩)).position q (Nat.lt_succ_self q) k

end Ivrii.Formal
