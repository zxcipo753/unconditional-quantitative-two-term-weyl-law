module
public import TwoTermWeylLawLean.R9Ivrii.AlgebraicSuffix

/-! ## No isolated nonalgebraic position in a closed optical identity -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q i : ℕ} {P : Path n} {g : Motion n}

theorem last_nonalgebraic_predecessor (hn : 1 ≤ n) (h : Valid q P)
    (hi : IdentityOnLines q P g) (hi' : i < q)
    (ht : AlgebraicIndependent ℝ (P.p (i+1)))
    (hs : ∀ j, i < j → j < q → ¬ AlgebraicIndependent ℝ (P.p (j+1))) :
    ∃ j < i, AlgebraicIndependent ℝ (P.p (j+1)) := by
  let L := FractionRing (R n)
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  obtain ⟨e,c,he,ha,hc⟩ := h.full
  obtain ⟨a,_,hb,_⟩ := h.full_at i hi'.le
  have hk : P.u i (a none) ≠ 0 := fun hz => hb (by rw [hz,map_zero])
  have hd := dependent_before_suffix L hn h hi hi' hs he ha
  exact dependent_end_predecessor L (h.prefix (show i+1 ≤ q from hi'))
    he ha hc hk ht (hd _)

theorem nonalgebraic_partner (hn : 1 ≤ n) (h : Valid q P)
    (hi : IdentityOnLines q P g) (hi' : i < q)
    (ht : AlgebraicIndependent ℝ (P.p (i+1))) :
    ∃ j < q, j ≠ i ∧ AlgebraicIndependent ℝ (P.p (j+1)) := by
  by_cases hs : ∀ j, i < j → j < q → ¬ AlgebraicIndependent ℝ (P.p (j+1))
  · obtain ⟨j,hj,hj'⟩ := last_nonalgebraic_predecessor hn h hi hi' ht hs
    exact ⟨j,hj.trans hi',hj.ne,hj'⟩
  · push Not at hs
    obtain ⟨j,hj,hj',hj''⟩ := hs
    exact ⟨j,hj',hj.ne',hj''⟩

end Ivrii.Formal
