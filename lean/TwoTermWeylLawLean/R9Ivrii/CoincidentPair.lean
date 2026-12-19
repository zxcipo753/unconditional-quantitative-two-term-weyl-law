module
public import TwoTermWeylLawLean.R9Ivrii.MixedTower

/-! # Cancelling consecutive algebraic contacts at the same formal point -/
public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q i : ℕ} {P : Path n} {g : Motion n}

theorem Valid.return_at_coincidence (h : Valid q P) (hi : i+1 < q)
    (ha : ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (hp : P.p (i+2) = P.p (i+1)) : P.u (i+2) = P.u i := by
  obtain ⟨F,_,_,_,hz,hg⟩ := (h.suffix (show i+1 ≤ q by omega)).contact_equation ha
  change MvPolynomial.aeval (P.p (i+1)) F = 0 at hz
  change gradient F (P.p (i+1)) ≠ 0 at hg
  obtain ⟨hn,hb⟩ := gradient_bounce h (by omega : i < q) hz hg
  have hz' : MvPolynomial.aeval (P.p (i+2)) F = 0 := by rwa [hp]
  have hg' : gradient F (P.p (i+2)) ≠ 0 := by rwa [hp]
  have hc := (gradient_bounce h hi hz' hg').2
  rw [hp] at hc
  apply smul_right_injective (V n) (pow_ne_zero 2 hn)
  dsimp only
  rw [← bounce_twice _ (P.u i),hb,bounce_smul,hc,← mul_smul,← pow_two]

theorem shorten_coincident (h : Valid (q+2) P) (hi : IdentityOnLines (q+2) P g)
    (hk : i+1 < q+2) (ha : ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (ht : P.travel (i+1) = 0) :
    ∃ Q, Valid q Q ∧ IdentityOnLines q Q g ∧ action q Q g = action (q+2) P g := by
  have hp : P.p (i+2) = P.p (i+1) := by rw [h.line _ hk,ht,zero_smul,add_zero]
  exact cancel_identical h hi hk hp (h.return_at_coincidence hk ha hp)

theorem Six.travel (h : Six P g) (hn : 1 ≤ n) (hi : i+1 < 6) :
    P.travel (i+1) ≠ 0 := by
  intro ht
  obtain ⟨Q,hv,hc,he⟩ := shorten_coincident (q := 4) h.valid h.closes hi
    (h.algebraic hn i (by omega)) ht
  exact h.nonzero (he.symm.trans (formal_four hn hv hc))

end Ivrii.Formal
