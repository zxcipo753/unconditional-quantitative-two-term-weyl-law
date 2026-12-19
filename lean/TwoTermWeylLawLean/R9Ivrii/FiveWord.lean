module
public import TwoTermWeylLawLean.R9Ivrii.ThreeAlgebraic
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.PeriodFour

/-! # Reduction of signed five-reflection identities to algebraic mirrors -/

public section
noncomputable section
namespace Ivrii.Formal
open MvPolynomial
variable {n : ℕ} {P : Path n} {g : Motion n}

theorem Motion.independent_apply (g : Motion n) {p : V n}
    (ha : AlgebraicIndependent ℝ p) : AlgebraicIndependent ℝ (g.apply p) := by
  have he : (aeval p : MvPolynomial (Axis n) ℝ →ₐ[ℝ] R n) ∘ g.affinePoly = g.apply p := by
    funext i
    simp [Motion.affinePoly,Motion.apply,Motion.rotate,Motion.shift,Matrix.mulVec,dotProduct,
      MvPowerSeries.c_eq_algebraMap]
  apply algebraicIndependent_iff.mpr
  intro F hf
  apply g.aeval_injective
  rw [map_zero]
  apply (algebraicIndependent_iff.mp ha)
  rwa [algHom_aeval_eq,he]

theorem formal_five_plane (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    {i : ℕ} (hle : i < 5) (hp : IsHyperplaneStep P i) : action 5 P g = 0 := by
  obtain ⟨A,b,hA,hb,he⟩ := push_hyperplane (q := 4) h hi hle hp
  exact he.symm.trans (formal_four hn hA hb)

theorem formal_five_alternating (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (ha : AlgebraicIndependent ℝ (P.p 2)) (hb : AlgebraicIndependent ℝ (P.p 4)) :
    action 5 P g = 0 := by
  obtain ⟨s,hs⟩ := hi.2
  let A := P.cycle 4 g s
  have hA : Valid 5 A := h.cycle hi.1 hs
  have iA : IdentityOnLines 5 A g := cycle_identity _ _ _ _
  obtain ⟨t,ht⟩ := iA.2
  let B := A.cycle 4 g t
  have hB : Valid 5 B := hA.cycle iA.1 ht
  have iB : IdentityOnLines 5 B g := cycle_identity _ _ _ _
  obtain ⟨u,hu⟩ := iB.2
  rw [← cycle_action (q := 4) h hi.1 hs,← cycle_action (q := 4) hA iA.1 ht,
    ← cycle_action (q := 4) hB iB.1 hu]
  apply formal_adjacent_prefix (q := 4) hn (hB.cycle iB.1 hu) (cycle_identity _ _ _ _)
    (by decide : 1+1 < 4)
  intro i hi' h1 h2
  rcases (show i = 0 ∨ i = 3 by omega) with rfl|rfl
  · exact .inl hb
  · exact .inl (g.inverse.independent_apply ha)

theorem formal_five_fourth (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (hb : AlgebraicIndependent ℝ (P.p 4)) : action 5 P g = 0 := by
  by_contra hne
  apply hne
  apply formal_three_then_free (q := 4) hn h hi (by decide)
  · intro i hlt hm
    rcases hm with ha|hp
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · apply hne
        apply formal_adjacent_prefix (q := 4) hn h hi (by decide : 1+1 < 4)
        intro k hk h1 h2
        rcases (show k = 0 ∨ k = 3 by omega) with rfl|rfl
        · exact .inl ha
        · exact .inl hb
      · exact hne (formal_five_alternating hn h hi ha hb)
      · apply hne
        apply formal_adjacent_prefix (q := 4) hn h hi (by decide : 0+1 < 4)
        intro k hk h0 h1
        rcases (show k = 2 ∨ k = 3 by omega) with rfl|rfl
        · exact .inl ha
        · exact .inl hb
    · exact hne (formal_five_plane hn h hi (by omega : i < 5) hp)
  · intro i hl hu
    obtain rfl : i = 3 := by omega
    exact .inl hb

theorem formal_five_second (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (ha : AlgebraicIndependent ℝ (P.p 2)) : action 5 P g = 0 := by
  have hz := formal_five_fourth hn h.back (reverse_identity (q := 4) h hi) ha
  rw [reverse_action hi] at hz
  exact neg_eq_zero.mp hz

theorem formal_five_last (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (ha : AlgebraicIndependent ℝ (P.p 5)) : action 5 P g = 0 := by
  obtain ⟨s,hp⟩ := hi.2
  rw [← cycle_action (q := 4) h hi.1 hp]
  exact formal_five_fourth hn (h.cycle hi.1 hp) (cycle_identity _ _ _ _) ha

theorem formal_five_free (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    {i : ℕ} (hle : i < 5) (hm : PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    action 5 P g = 0 := by
  rcases hm with ha|hp
  · interval_cases i
    · have hz := formal_five_last hn h.back (reverse_identity (q := 4) h hi) ha
      rw [reverse_action hi] at hz
      exact neg_eq_zero.mp hz
    · exact formal_five_second hn h hi ha
    · obtain ⟨s,hp⟩ := hi.2
      rw [← cycle_action (q := 4) h hi.1 hp]
      exact formal_five_second hn (h.cycle hi.1 hp) (cycle_identity _ _ _ _) ha
    · exact formal_five_fourth hn h hi ha
    · exact formal_five_last hn h hi ha
  · exact formal_five_plane hn h hi hle hp

end Ivrii.Formal

namespace Ivrii
open Formal

theorem theoremB_iff_five_algebraic_and_long :
    TheoremB ↔ ∀ n, 1 ≤ n → ∀ q, 4 ≤ q → ∀ (P : Formal.Path n) g,
      RemainingPath q P g → (q = 4 → ∀ i < 5, ¬ (P.graph i).nonalgebraic) →
      action (q+1) P g = 0 := by
  rw [theoremB_iff_from_five]
  refine ⟨fun h n hn q hq P g hr _ => h n hn q hq P g hr,?_⟩
  intro h n hn q hq P g hr
  by_contra hne
  apply hne (h n hn q hq P g hr ?_)
  rintro rfl i hi ha
  exact hne (formal_five_free hn hr.valid hr.closes hi
    (.inl ((hr.valid.nonalgebraic_at hi).mp ha)))

end Ivrii
