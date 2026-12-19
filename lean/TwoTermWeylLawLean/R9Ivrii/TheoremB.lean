module

public import TwoTermWeylLawLean.R9Ivrii.JointWordInduction
public import TwoTermWeylLawLean.R9Ivrii.LineSectionGalois
public import TwoTermWeylLawLean.R9Ivrii.PrefixKernel
public import TwoTermWeylLawLean.R9Ivrii.FourReduction
public import TwoTermWeylLawLean.R9Ivrii.TwoWildWord
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.TheoremAFromB
import Mathlib.Tactic.FieldSimp

/-! # From a reduced word model to the action on formal lines

The model only needs to contain the marked field of the prefix before the
last reflection. Discriminants are compared up to squares in the line field.
The geometric construction of the model and freeness at nonalgebraic ends
are explicit hypotheses.
-/

@[expose] public section
noncomputable section
namespace Ivrii.Formal

variable {Label M : Type} {S : WordSystem Label} [Field M] [CharZero M] {n : ℕ}

/-- The remaining freeness input to the simultaneous induction. -/
def ReducedWordModel.FreeEnds (rm : ReducedWordModel S M) : Prop :=
  ∀ N, IndAll rm N →
    ∀ {a c : Letter Label} {I : List (Letter Label)} (p : rm.Path (a :: (I ++ [c]))),
      (a :: (I ++ [c])).length = N + 1 →
      S.kind a.label = .nonalgebraic → S.kind c.label = .nonalgebraic →
      FreeOver (rm.lineF (rm.endCut (rm.headPath p))) (rm.field (rm.headPath p))
        (rm.field (rm.tailPath p))

variable [Algebra ℝ M]

omit [CharZero M] in
private theorem signProd_discs {K : Subfield M} {δ : Label → M} {v : Vars n → M}
    (xs : List Label) (h : ∀ a ∈ xs, ∃ Q : Quadric n, SqEq K (δ a) (MvPolynomial.aeval v Q.disc)) :
    ∃ Qs : List (Quadric n), SqEq K (signProd δ xs) (MvPolynomial.aeval v (discProd Qs)) := by
  induction xs with
  | nil =>
    exact ⟨[], by simp only [discProd, List.map_nil, List.prod_nil, map_one, signProd_nil]
                  exact sqEq_refl _ _⟩
  | cons a xs ih =>
    obtain ⟨Q, hQ⟩ := h a (by simp)
    obtain ⟨Qs, hQs⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨Q :: Qs, ?_⟩
    rw [signProd_cons, show discProd (Q :: Qs) = Q.disc * discProd Qs from rfl, map_mul]
    exact sqEq_mul hQ hQs

theorem ReducedWordModel.kernelBound (rm : ReducedWordModel S M) (hfree : rm.FreeEnds)
    {W : List (Letter Label)} (p : rm.Path W) (v : Vars n → M)
    (hdisc : ∀ A, S.kind A = .quadric → AvailableAtFront S A W →
      ∃ Q : Quadric n, SqEq (rm.lineF (rm.startCut p)) (rm.signClass A (rm.startCut p))
        (MvPolynomial.aeval v Q.disc)) :
    KernelBound v (rm.lineF (rm.startCut p)) (rm.field p) := by
  classical
  let K := rm.lineF (rm.startCut p)
  refine ⟨rm.start_le p, ?_⟩
  intro y hy hy2
  by_cases h0 : y = 0
  · exact ⟨[], 0, K.zero_mem, by simp [h0]⟩
  obtain ⟨xs, _, hav, hs⟩ := (line_kernel_exact rm hfree p hy2 (pow_ne_zero 2 h0)).mp ⟨y, hy, rfl⟩
  obtain ⟨Qs, hQs⟩ := signProd_discs xs (fun a ha => hdisc a (hav a ha).1 (hav a ha).2)
  obtain ⟨z, hz, hz0, he⟩ := sqEq_trans hs hQs
  refine ⟨Qs, y ^ 2 / z, K.div_mem hy2 hz, ?_⟩
  rw [he, div_pow]
  field_simp

variable {q : ℕ} {P : Path n} {g : Motion n}

/-- Realize the prefix inside a reduced word over the complex phase field. -/
def ModeledPrefix (P : Path n) (q : ℕ) (c : Vars n → R n) : Prop :=
  ∃ (Label : Type) (S : WordSystem Label) (rm : ReducedWordModel S (PhaseAlg n))
    (W : List (Letter Label)) (p : rm.Path W),
    rm.FreeEnds ∧
    rm.lineF (rm.startCut p) = (lineField ℂ (phaseEmb n).toRingHom c).toSubfield ∧
    (pathField ℂ (phaseEmb n).toRingHom c q P).toSubfield ≤ rm.field p ∧
    ∀ A, S.kind A = .quadric → AvailableAtFront S A W →
      ∃ Q : Quadric n, SqEq (rm.lineF (rm.startCut p)) (rm.signClass A (rm.startCut p))
        (MvPolynomial.aeval (phaseEmb n ∘ c) Q.disc)

theorem formal_of_modeled_prefix (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) {e : Axes n} {c : Vars n → R n}
    (he : MvPowerSeries.constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : AlgebraicIndependent ℝ c) (hm : ModeledPrefix P q c) :
    action (q+1) P g = 0 := by
  obtain ⟨_, _, rm, _, p, hfree, hline, hpath, hd⟩ := hm
  have hk := rm.kernelBound hfree p (phaseEmb n ∘ c) hd
  rw [hline] at hk
  apply formal_complex_kernel hn h hi (phaseEmb n) (phaseEmb_injective n) he
    (fun i => (ha i).1) hc _ hk
  apply Supports.close_chart hn h hi (phaseEmb_injective n) he ha _ hk.1
  have hs : ContainsMarks (phaseEmb n).toRingHom
      (pathField ℂ (phaseEmb n).toRingHom c q P).toSubfield q P := by
    apply path_contains
    intro r
    exact ⟨algebraMap ℝ ℂ r, by
      rw [← IsScalarTower.algebraMap_apply ℝ ℂ (PhaseAlg n), MvPowerSeries.c_eq_algebraMap]
      exact (phaseEmb n).commutes r⟩
  exact ContainsMarks.supports
    ⟨fun r => hpath (hs.constants r), fun i hi j => hpath (hs.position i hi j),
      fun i hi is => hpath (hs.jets i hi is)⟩

/-- A shortest representative of an action, allowing the final motion to change. -/
def ShortestAction (q : ℕ) (P : Path n) (g : Motion n) : Prop :=
  ∀ r < q, ∀ (A : Path n) (b : Motion n), Valid r A → IdentityOnLines r A b →
    action r A b ≠ action q P g

/-- Restrictions imposed by the solved short cases and by elementary reductions.
The index q counts only the prefix, excluding the closing reflection. -/
structure RemainingPath (q : ℕ) (P : Path n) (g : Motion n) : Prop where
  length : 3 ≤ q
  valid : Valid (q+1) P
  closes : IdentityOnLines (q+1) P g
  shortest : ShortestAction (q+1) P g
  nonlinear : ∀ i < q+1, ¬ IsHyperplaneStep P i
  noCancellation : ∀ i, i+1 < q+1 → P.p (i+2) = P.p (i+1) → P.u (i+2) ≠ P.u i
  four : q = 3 → ∀ i < 4, ¬ (P.graph i).nonalgebraic
  outsidePair : ∀ j, j+1 < q → ∃ i < q, i ≠ j ∧ i ≠ j+1 ∧ ¬ (P.graph i).nonalgebraic
  exceptionalMarks : ∀ j < q, ∃ i < q, i ≠ j ∧ ¬ NullArc.RegularMark (P.p (i+1))

theorem shortest_nonzero_remaining (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hs : ShortestAction (q+1) P g)
    (hne : action (q+1) P g ≠ 0) : RemainingPath q P g := by
  have hq : 3 ≤ q := by
    by_contra hlt
    exact hne (formal_upto_three hn (by omega) h hi)
  refine ⟨hq, h, hi, hs, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi' hp
    obtain ⟨A, b, hv, hc, he⟩ := push_hyperplane h hi hi' hp
    exact hs q (by omega) A b hv hc he
  · intro i hi' hp hu
    cases q with
    | zero => omega
    | succ r =>
      obtain ⟨A, hv, hc, he⟩ := cancel_identical h hi hi' hp hu
      exact hs r (by omega) A g hv hc he
  · rintro rfl i hi' ha
    exact four_algebraic hn h hi hne i hi' (.inl ((h.nonalgebraic_at hi').mp ha))
  · intro j hj
    by_contra hex
    apply hne
    apply formal_adjacent_prefix hn h hi hj
    intro i hi' hij hij'
    left
    apply (h.nonalgebraic_at (by omega : i < q+1)).mp
    exact Classical.byContradiction fun ha => hex ⟨i, hi', hij, hij', ha⟩
  · intro j hj
    by_contra hex
    apply hne
    apply formal_noncircular_except hn h hi hj
    exact fun i hi' hij => Classical.byContradiction fun ha => hex ⟨i, hi', hij, ha⟩

end Ivrii.Formal

namespace Ivrii
open Formal

/-- It suffices to handle shortest representatives satisfying the restrictions above. -/
theorem theoremB_iff_remaining :
    TheoremB ↔ ∀ n, 1 ≤ n → ∀ q (P : Formal.Path n) g,
      RemainingPath q P g → action (q+1) P g = 0 := by
  refine ⟨fun h n hn q P g hr => h n hn _ P g hr.valid hr.closes, ?_⟩
  intro step n hn q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro P g hv hi
    by_cases hs : ShortestAction q P g
    · cases q with
      | zero => exact formal_upto_three hn (by decide) hv hi
      | succ r =>
        by_contra hne
        exact hne (step n hn r P g (shortest_nonzero_remaining hn hv hi hs hne))
    unfold ShortestAction at hs
    push Not at hs
    obtain ⟨r, hr, A, b, hv', hi', he⟩ := hs
    exact he.symm.trans (ih r hr A b hv' hi')

/-- The only model construction needed by this reduction is for a shortest
path's prefix, in one nonsingular chart of its initial line. -/
def PrefixModels : Prop :=
  ∀ n, 1 ≤ n → ∀ q (P : Formal.Path n) g, RemainingPath q P g →
    ∃ (e : Axes n) (c : Vars n → R n),
      MvPowerSeries.constantCoeff (P.u 0 (e none)) ≠ 0 ∧
      (∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
        P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none)) ∧
      AlgebraicIndependent ℝ c ∧ ModeledPrefix P q c

theorem theoremB_of_prefixModels (hm : PrefixModels) : TheoremB := by
  apply theoremB_iff_remaining.mpr
  intro n hn q P g hr
  obtain ⟨_, _, he, ha, hc, hp⟩ := hm n hn q P g hr
  exact formal_of_modeled_prefix hn hr.valid hr.closes he ha hc hp

theorem theoremA_of_prefixModels (hm : PrefixModels) : TheoremA :=
  Dynamical.theoremA_of_theoremB (theoremB_of_prefixModels hm)

end Ivrii
