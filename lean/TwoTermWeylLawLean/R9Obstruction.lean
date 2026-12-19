module
public import TwoTermWeylLawLean.R9Formal
public import TwoTermWeylLawLean.R9Positive

/-! Exact descent from arbitrarily high Weyl jets to an ordinary real
positive formal billiard cycle, including all independent graph contacts. -/
@[expose] public section
noncomputable section
open MvPowerSeries Matrix Ivrii.Formal
namespace Weyl.Jet.Bridge
variable {n q : ℕ} {K : Type} [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem positive_of_unbounded (hq : 0 < q) (hn : ¬ (failures (n+1) q).Nonempty) :
    PositiveOrbit n q :=
  (real_cycle hq hn).elim fun P => assemble P hq

theorem failure_of_positive (hq : 0 < q) (h : ¬ PositiveOrbit n q) :
    (failures (n+1) q).Nonempty :=
  Classical.byContradiction fun hf => h (positive_of_unbounded hq hf)

theorem closed_action (hq : 0 < q) (hn : ¬ (failures (n+1) q).Nonempty) :
    ∃ P : Ivrii.Formal.Path n, Ivrii.Formal.Valid q P ∧
      IdentityOnLines q P (identityMotion n) ∧
      0 < constantCoeff (action q P (identityMotion n)) ∧
      P.u q = P.u 0 ∧ P.p q = P.p 0 ∧ ∀ i < q, 0 < constantCoeff (P.travel i) := by
  obtain ⟨P,hv,hu,hp,ht⟩ := positive_of_unbounded hq hn
  exact ⟨P,hv,⟨by simpa only [identity_rotate] using hu,0,by simp [hp]⟩,
    cyclic_positive hv hq hu hp ht,hu,hp,ht⟩

theorem failure_of_signed (hq : 0 < q)
    (h : ∀ P : Ivrii.Formal.Path n, Ivrii.Formal.Valid q P →
      IdentityOnLines q P (identityMotion n) → action q P (identityMotion n) = 0) :
    (failures (n+1) q).Nonempty := by
  by_contra hn
  obtain ⟨P,hv,hi,hp,_⟩ := closed_action hq hn
  rw [h P hv hi,map_zero] at hp
  exact lt_irrefl _ hp

end Weyl.Jet.Bridge
