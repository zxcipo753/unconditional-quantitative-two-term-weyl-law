module

public import TwoTermWeylLawLean.R9Ivrii.MarkedDegree
public import TwoTermWeylLawLean.R9Ivrii.FourFields

/-! # Lifting the second contact of a pair of algebraic mirrors -/

public section
noncomputable section
namespace Ivrii.Formal

open NullArc
variable {n : ℕ} {P : Path n} {a e : Axes n} {v b : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

theorem Valid.contact_equation (h : Valid 1 P)
    (ha : ¬ PlaneOrNonalgebraic (P.graph 0) (P.p 1)) :
    ∃ G : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval (P.graph 0).plot G = 0 ∧
      Irreducible (complexifyPoly (Axis n) G) ∧ 2 ≤ G.totalDegree ∧
      MvPolynomial.aeval (P.p 1) G = 0 ∧ gradient G (P.p 1) ≠ 0 := by
  have hn : ¬ (P.graph 0).nonalgebraic := fun hn =>
    ha (.inl ((h.nonalgebraic_at Nat.one_pos).mp hn))
  obtain ⟨G,_,hz,_,_,_,hir,hd,hpos⟩ := graph_minimal_poly_abs_irred hn
  have hi := h.incidence 0 Nat.one_pos
  have hf : Full (P.p 1) (P.u 0) := by
    rw [h.line 0 Nat.one_pos]
    exact h.full.shift _
  have hinj := graph_subst_injective hf (h.unit 0 (Nat.zero_le _)) hi (h.transverse 0 Nat.one_pos)
  have he (Q : MvPolynomial (Axis n) ℝ) :
      MvPolynomial.aeval (P.p 1) Q = 0 ↔ MvPolynomial.aeval (P.graph 0).plot Q = 0 := by
    rw [← map_eq_zero_iff _ hinj (x := MvPolynomial.aeval (P.graph 0).plot Q),algHom_aeval_eq,hi.plot]
  exact ⟨G,hz,hir,totalDegree_ge_two_of_non_hyperplane hi (fun hp => ha (.inr hp)) hz hd hpos,
    (he G).mpr hz,fun hg => hd ((he _).mp (congrFun hg _))⟩

theorem Valid.second_degree (h : Valid 2 P) (hs : Start P a v) (ht : Start (P.suffix 1) e b)
    (ha : ¬ PlaneOrNonalgebraic (P.graph 0) (P.p 1))
    {G : MvPolynomial (Axis n) ℝ} (hz : MvPolynomial.aeval (P.graph 1).plot G = 0)
    (hir : Irreducible (complexifyPoly (Axis n) G)) (hd : 2 ≤ G.totalDegree)
    (hne : P.travel 1 ≠ 0) :
    G.totalDegree - 1 ≤ (minpoly (pathField ℂ φ v 1 P).toSubfield
      (phaseEmb n (P.p 2 (e none)))).natDegree := by
  classical
  have h0 := h.prefix (by decide : 1 ≤ 2)
  have h1 := h.suffix (by decide : 1+1 ≤ 2)
  obtain ⟨F,hF,hfi,hfd,_,_⟩ := h0.contact_equation ha
  have han : ¬ (P.graph 0).nonalgebraic := fun hn =>
    ha (.inl ((h0.nonalgebraic_at Nat.one_pos).mp hn))
  have he (Q : MvPolynomial (Axis n) ℝ) :
      (complexifyPoly (Axis n) Q).totalDegree = Q.totalDegree := by
    unfold complexifyPoly MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective Q Complex.ofRealHom.injective]
  have hc : AlgebraicIndependent ℂ (phaseEmb n ∘ b) :=
    ((independent_of_jacobian ht.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hx := (h0.incidence 0 Nat.one_pos).section_root (e := e) (c := b)
    (fun i => (ht.chart i).2) hF
  have hy := (h1.incidence 0 Nat.one_pos).section_root
    (fun i => (incident_shift_coordinates h1 ht.chart i).2) hz
  have hn : phaseEmb n (P.p 1 (e none)) ≠ phaseEmb n (P.p (1+1) (e none)) := by
    apply (phaseEmb_injective n).ne
    have hu : P.u 1 (e none) ≠ 0 := by
      have hh : MvPowerSeries.constantCoeff (P.u 1 (e none)) ≠ 0 := ht.first
      exact fun he' => hh (by rw [he',map_zero])
    rw [h.line 1 (by decide),Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact fun h' => (mul_ne_zero hne hu) (add_left_cancel (h'.symm.trans (add_zero _).symm))
  rw [pathField_reverse_C n h0 hs.first hs.chart ht.first ht.chart,
    h0.back.one_sheet (show Start (P.back 1) e b from ⟨ht.first,ht.chart,ht.jac⟩) han]
  have hd' := section_degree_pair e hc hfi (by rw [he]; exact hfd) hir
    (by rw [he]; exact hd) hx hy hn
  dsimp only at hd'
  rw [he] at hd'
  apply le_trans _ hd'.symm.le
  split <;> omega

theorem Valid.second_passable (h : Valid 2 P) (hs : Start P a v)
    (ha : ∀ i < 2, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (hg : cut (PhaseFrac n) v P 2 ≠ cut (PhaseFrac n) v P 1)
    {k : Axis n} (hk : P.u 1 k ≠ 0) : Passable (PhaseFrac n) v P 1 k := by
  let E := cut (PhaseFrac n) v P 1
  let y := ι (P.p 2 k)
  by_cases halg : IsAlgebraic E y
  · have hy : y ∉ E := fun he => hg (step_eq_of_height_mem (PhaseFrac n) h
      hs.first hs.chart hs.jac hk he)
    have hne : P.travel 1 ≠ 0 := by
      intro he
      apply hy
      unfold y
      rw [h.line 1 (by decide),he,zero_smul,add_zero]
      exact (cut_marks (PhaseFrac n) v P 1).position 0 Nat.one_pos k
    obtain ⟨e,b,hb,hl,hj⟩ := h.full_at 1 (by decide)
    have ht : Start (P.suffix 1) e b := ⟨hb,hl,hj⟩
    obtain ⟨G,hz,hir,hd,hp,hn⟩ := (h.suffix (by decide : 1+1 ≤ 2)).contact_equation
      (ha 1 (by decide))
    refine .inr ⟨G,hp,hn,.inr ?_⟩
    have hd' := h.second_degree hs ht (ha 0 (by decide)) hz hir hd hne
    have h2 : 2 ≤ (minpoly E y).natDegree :=
      (minpoly.two_le_natDegree_iff halg.isIntegral).mpr (by
        rintro ⟨z, he⟩
        exact hy (he ▸ z.2))
    have hm : ι (P.p 2 (e none)) ∈ insertRoot E y := by
      have he : cut (PhaseFrac n) v P 2 = insertRoot E y :=
        (algebraic_step (PhaseFrac n) h hs.first hs.chart hs.jac hk halg).1
      rw [← he]
      exact (cut_marks (PhaseFrac n) v P 2).position 1 (by decide) _
    have ht' := degree_le_of_mem halg hm
    have hal : IsAlgebraic E (ι (P.p 2 (e none))) := by
      let H := IntermediateField.adjoin E ({y} : Set (PhaseFrac n))
      let _ : FiniteDimensional E H := IntermediateField.adjoin.finiteDimensional halg.isIntegral
      exact algebraic_in_field (E := H) hm
    have hmap := degree_le_of_map (K := (pathField ℂ φ v 1 P).toSubfield) (fracToAlg n)
      (fun z hz => by rw [pathField_complex_eq]; exact imaginaryBase_mem _ _ hz) hal
    have hd'' := hd'.trans (hmap.trans ht')
    change G.totalDegree < 2 * (minpoly E y).natDegree
    omega
  · exact .inl ⟨k,halg⟩

end Ivrii.Formal
