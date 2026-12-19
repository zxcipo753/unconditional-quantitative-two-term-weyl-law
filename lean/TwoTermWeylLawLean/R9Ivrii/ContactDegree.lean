module

public import TwoTermWeylLawLean.R9Ivrii.TheoremB

/-! # Degree of an actual contact over the field of its incoming line -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal
variable {n q i : ℕ} {P : Path n} {g : Motion n} {G : Graph n} {p : V n}
    {e : Axes n} {c : Vars n → R n}

/-- Incidence transfers the polynomial of a graph to the line parameter
of the contact in the complex phase field. -/
theorem Graph.Incident.section_root (hp : G.Incident p)
    (hline : ∀ i, p (e (some i)) = c (.inr i) + c (.inl i) * p (e none))
    {F : MvPolynomial (Axis n) ℝ} (hF : MvPolynomial.aeval G.plot F = 0) :
    (lineSectionPolyC e (phaseEmb n ∘ c) (complexifyPoly (Axis n) F)).eval
      (phaseEmb n (p (e none))) = 0 := by
  let φ := phaseEmb n
  let t := φ (p (e none))
  let v : Axis n → Polynomial (PhaseAlg n) := fun j =>
    match e.symm j with
    | none => X
    | some i => C (φ (c (.inr i))) + C (φ (c (.inl i))) * X
  let ev := (aeval t : Polynomial (PhaseAlg n) →ₐ[PhaseAlg n] PhaseAlg n).restrictScalars ℝ
  have hcoord : ev ∘ v = φ ∘ p := by
    funext j
    obtain ⟨(_ | i), rfl⟩ := e.surjective j
    · simp [ev, v, t]
    · simp [ev, v, t, hline]
  have hpos : MvPolynomial.aeval p F = 0 := by
    have h := congrArg (MvPowerSeries.substAlgHom (Graph.admissible hp) :
      MvPowerSeries (Fin n) ℝ →ₐ[ℝ] R n) hF
    rwa [algHom_aeval_eq, hp.plot, map_zero] at h
  rw [lineSectionPolyC_complexify, ← coe_aeval_eq_eval]
  change ev (MvPolynomial.aeval v F) = 0
  rw [algHom_aeval_eq, hcoord, ← algHom_aeval_eq, hpos, map_zero]

/-- This degree calculation is over the incoming line alone. Adjoining
other contacts before this one may change the minimal polynomial. -/
theorem Graph.Incident.contact_degree (hp : G.Incident p)
    (hline : ∀ i, p (e (some i)) = c (.inr i) + c (.inl i) * p (e none))
    (hc : AlgebraicIndependent ℝ c) (halg : ¬ G.nonalgebraic)
    (hnl : ¬ ∀ j, ∃ r : ℝ, G.normal p j = MvPowerSeries.C r) :
    ∃ F : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval G.plot F = 0 ∧
      Irreducible (complexifyPoly (Axis n) F) ∧ 2 ≤ F.totalDegree ∧
      (minpoly (sectionBase (phaseEmb n ∘ c)) (phaseEmb n (p (e none)))).natDegree =
        F.totalDegree := by
  obtain ⟨F, _, hz, _, _, _, hir, hd, hpos⟩ := graph_minimal_poly_abs_irred halg
  have hdeg := totalDegree_ge_two_of_non_hyperplane hp hnl hz hd hpos
  refine ⟨F, hz, hir, hdeg, ?_⟩
  have hmap : (complexifyPoly (Axis n) F).totalDegree = F.totalDegree := by
    unfold complexifyPoly MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective F Complex.ofRealHom.injective]
  have hac : AlgebraicIndependent ℂ (phaseEmb n ∘ c) :=
    (hc.map' (phaseEmb_injective n)).extendScalars ℂ
  let f := lineSectionPolyC e (sectionCoords (phaseEmb n ∘ c)) (complexifyPoly (Axis n) F)
  have hf : Irreducible f ∧ f.natDegree = (complexifyPoly (Axis n) F).totalDegree :=
    lineSectionPolyC_irreducible e hac hir (hmap.symm ▸ hdeg)
  have hr : aeval (phaseEmb n (p (e none))) f = 0 :=
    (section_aeval e _ _ _).trans (hp.section_root hline hz)
  rw [← minpoly.eq_of_irreducible hf.1 hr,
    natDegree_mul hf.1.ne_zero (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.1.ne_zero))),
    natDegree_C, Nat.add_zero, hf.2, hmap]

/-- Outside each adjacent pair of prefix positions there must be a
nonlinear contact whose line parameter has degree at least two. -/
theorem RemainingPath.contact_outside_pair (hr : RemainingPath q P g)
    {j : ℕ} (hj : j+1 < q) :
    ∃ i < q, i ≠ j ∧ i ≠ j+1 ∧ ∃ (e : Axes n) (c : Vars n → R n),
      AlgebraicIndependent ℝ c ∧
      (∀ l, P.u i (e (some l)) = c (.inl l) * P.u i (e none) ∧
        P.p (i+1) (e (some l)) = c (.inr l) + c (.inl l) * P.p (i+1) (e none)) ∧
      2 ≤ (minpoly (sectionBase (phaseEmb n ∘ c))
        (phaseEmb n (P.p (i+1) (e none)))).natDegree := by
  obtain ⟨i, hi, hij, hij', halg⟩ := hr.outsidePair j hj
  have h := hr.valid
  have hi' : i < q+1 := by omega
  have hfull : Full (P.p (i+1)) (P.u i) := by
    rw [h.line i hi']
    exact (h.full_at i hi'.le).shift _
  obtain ⟨a, v, _, hline, hv⟩ := hfull.independent
  obtain ⟨F, _, _, hd, hm⟩ := (h.incidence i hi').contact_degree
    (fun l => (hline l).2) hv halg (hr.nonlinear i hi')
  exact ⟨i, hi, hij, hij', a, v, hv, hline, hm.symm ▸ hd⟩

end Ivrii.Formal
