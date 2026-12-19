module
public import TwoTermWeylLawLean.R9Ivrii.TangentGalois

/-! # Symmetric splitting for actual contacts of arbitrary degree -/

public section
noncomputable section
namespace Ivrii.Formal
open Polynomial NullArc

variable {n : ℕ} {M : Type} [Field M] [CharZero M] [Algebra ℂ M] [Algebra ℝ M]
  [IsScalarTower ℝ ℂ M] [IsAlgClosed M] {c : Vars n → M} {y : M} {i : Fin n}
  (w : TangentSlice c y i) (e : Axes n) (hc : AlgebraicIndependent ℂ c)
  {F : MvPolynomial (Axis n) ℝ} (hir : Irreducible (complexifyPoly (Axis n) F))
  (hy : (lineSectionPolyC e c (complexifyPoly (Axis n) F)).eval y = 0)

include w hc hir hy in
theorem TangentSlice.split (hd : 2 ≤ F.totalDegree) :
    let K := (sectionBase c).toSubfield
    ∃ δ, SymSplit K (insertRoot K y) (sectionClosure e c (complexifyPoly (Axis n) F)).toSubfield
      F.totalDegree δ := by
  intro K
  let G := complexifyPoly (Axis n) F
  let f := lineSectionPolyC e (sectionCoords c) G
  have hf : Irreducible f ∧ f.natDegree = G.totalDegree :=
    lineSectionPolyC_irreducible e hc hir (by rw [complex_degree]; exact hd)
  let N := IntermediateField.adjoin (sectionBase c) (f.rootSet M)
  let _ : IsSplittingField (sectionBase c) N f :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let _ : FiniteDimensional (sectionBase c) N := IsSplittingField.finiteDimensional N f
  let _ : IsGalois (sectionBase c) N := IsGalois.of_separable_splitting_field hf.1.separable
  let _ : IsSplittingField K (show IntermediateField K M from N) f :=
    (inferInstance : IsSplittingField (sectionBase c) N f)
  obtain ⟨x,hx,h0,hr,hg⟩ := roots_numbered (K := K) (N := N) (f := f) hf.1.separable
    (hf.2.trans (complex_degree F)) ⟨0,by omega⟩ ((section_aeval e c G y).trans hy)
  obtain ⟨ρ,hρ⟩ := w.symmetric e hc hir hd hy N x hx hr hg
  let _ : FiniteDimensional K (show IntermediateField K M from N) :=
    (inferInstance : FiniteDimensional (sectionBase c) N)
  let _ : IsGalois K (show IntermediateField K M from N) :=
    (inferInstance : IsGalois (sectionBase c) N)
  rw [← h0]
  exact ⟨_,symSplit_of_sheet_action (K := K) (N := N) hd x hx ρ hρ⟩

include w hc hir hy in
theorem TangentSlice.split_pair (hd : 3 ≤ F.totalDegree)
    {z : M} (hz : (lineSectionPolyC e c (complexifyPoly (Axis n) F)).eval z = 0)
    (hne : y ≠ z) :
    let K := (sectionBase c).toSubfield
    ∃ δ, SymSplitPair K (insertRoot K y) (insertRoot K z)
      (sectionClosure e c (complexifyPoly (Axis n) F)).toSubfield F.totalDegree δ := by
  intro K
  let G := complexifyPoly (Axis n) F
  let f := lineSectionPolyC e (sectionCoords c) G
  have hf : Irreducible f ∧ f.natDegree = G.totalDegree :=
    lineSectionPolyC_irreducible e hc hir (by rw [complex_degree]; omega)
  let N := IntermediateField.adjoin (sectionBase c) (f.rootSet M)
  let _ : IsSplittingField (sectionBase c) N f :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let _ : FiniteDimensional (sectionBase c) N := IsSplittingField.finiteDimensional N f
  let _ : IsGalois (sectionBase c) N := IsGalois.of_separable_splitting_field hf.1.separable
  let _ : IsSplittingField K (show IntermediateField K M from N) f :=
    (inferInstance : IsSplittingField (sectionBase c) N f)
  obtain ⟨x,hx,h0,h1,hr,hg⟩ := roots_numbered_pair (K := K) (N := N) (f := f) hf.1.separable
    (hf.2.trans (complex_degree F)) ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)
    ((section_aeval e c G y).trans hy) ((section_aeval e c G z).trans hz) hne
  obtain ⟨ρ,hρ⟩ := w.symmetric e hc hir (by omega) hy N x hx hr hg
  let _ : FiniteDimensional K (show IntermediateField K M from N) :=
    (inferInstance : FiniteDimensional (sectionBase c) N)
  let _ : IsGalois K (show IntermediateField K M from N) :=
    (inferInstance : IsGalois (sectionBase c) N)
  rw [← h0,← h1]
  exact ⟨_,symSplitPair_of_sheet_action (K := K) (N := N) hd x hx ρ hρ⟩

variable {P : Path n} {a e : Axes n} {v b : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

theorem Valid.section_tangent (h : Valid 1 P) (hs : Start P e b)
    (hz : MvPolynomial.aeval (P.graph 0).plot F = 0)
    (hir : Irreducible (complexifyPoly (Axis n) F)) (hd : 2 ≤ F.totalDegree) :
    ∃ i, Nonempty (TangentSlice (phaseEmb n ∘ b) (phaseEmb n (P.p 1 (e none))) i) := by
  apply h.tangent_slice hs
  let u := phaseEmb n ∘ b
  let y := phaseEmb n (P.p 1 (e none))
  have hv : AlgebraicIndependent ℂ u :=
    ((independent_of_jacobian hs.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hy := (h.incidence 0 Nat.one_pos).section_root
    (fun i => (incident_shift_coordinates h hs.chart i).2) hz
  have hdeg : 2 ≤ (complexifyPoly (Axis n) F).totalDegree := by rw [TangentSlice.complex_degree]; exact hd
  obtain ⟨hfin,hgal,x,hx,h0,_,hsec,hpair⟩ := section_sheets e hv hir hdeg hy
  have hs' := (sheet_simple x hx hsec hpair ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)).1
  rw [h0] at hs'
  exact fun he => hs'.not_ge (insertRoot_le le_rfl he)

theorem Valid.symmetric_contact (h : Valid 1 P) (hs : Start P e b)
    (hz : MvPolynomial.aeval (P.graph 0).plot F = 0)
    (hir : Irreducible (complexifyPoly (Axis n) F)) (hd : 2 ≤ F.totalDegree) :
    ∃ δ, SymSplit (lineField ℂ φ b).toSubfield (pathField ℂ φ b 1 P).toSubfield
      (sectionClosure e (phaseEmb n ∘ b) (complexifyPoly (Axis n) F)).toSubfield F.totalDegree δ := by
  have ha : ¬ (P.graph 0).nonalgebraic := fun hi =>
    hir.ne_zero (by rw [(algebraicIndependent_iff.mp hi) F hz,map_zero])
  obtain ⟨_,⟨w⟩⟩ := h.section_tangent hs hz hir hd
  rw [h.one_sheet hs ha]
  exact w.split e (((independent_of_jacobian hs.jac).map' (phaseEmb_injective n)).extendScalars ℂ)
    hir ((h.incidence 0 Nat.one_pos).section_root
      (fun i => (incident_shift_coordinates h hs.chart i).2) hz) hd

theorem Valid.symmetric_pair (h : Valid 2 P) (hs : Start P a v) (ht : Start (P.suffix 1) e b)
    {G : MvPolynomial (Axis n) ℝ} (hz : MvPolynomial.aeval (P.graph 0).plot G = 0)
    (hz' : MvPolynomial.aeval (P.graph 1).plot G = 0)
    (hir : Irreducible (complexifyPoly (Axis n) G)) (hd : 3 ≤ G.totalDegree)
    (hne : P.travel 1 ≠ 0) :
    ∃ δ, SymSplitPair (lineField ℂ φ b).toSubfield (pathField ℂ φ v 1 P).toSubfield
      (pathField ℂ φ b 1 (P.suffix 1)).toSubfield
      (sectionClosure e (phaseEmb n ∘ b) (complexifyPoly (Axis n) G)).toSubfield G.totalDegree δ := by
  have ha (i : ℕ) (h0 : MvPolynomial.aeval (P.graph i).plot G = 0) :
      ¬ (P.graph i).nonalgebraic := by
    intro hi
    exact hir.ne_zero (by rw [(algebraicIndependent_iff.mp hi) G h0,map_zero])
  have hc : AlgebraicIndependent ℂ (phaseEmb n ∘ b) :=
    ((independent_of_jacobian ht.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have h0 := h.prefix (by decide : 1 ≤ 2)
  have h1 := h.suffix (by decide : 1+1 ≤ 2)
  rw [pathField_reverse_C n h0 hs.first hs.chart ht.first ht.chart,
    h0.back.one_sheet (show Start (P.back 1) e b from ⟨ht.first,ht.chart,ht.jac⟩) (ha 0 hz),
    h1.one_sheet ht (ha 1 hz')]
  obtain ⟨_,⟨w⟩⟩ := h0.back.section_tangent
    (show Start (P.back 1) e b from ⟨ht.first,ht.chart,ht.jac⟩) hz hir (by omega)
  refine w.split_pair e hc hir ?_ hd ?_ ?_
  · exact (h0.incidence 0 Nat.one_pos).section_root (fun i => (ht.chart i).2) hz
  · exact (h.incidence 1 (by decide)).section_root
      (fun i => (incident_shift_coordinates h1 ht.chart i).2) hz'
  · change phaseEmb n (P.p 1 (e none)) ≠ phaseEmb n (P.p (1+1) (e none))
    apply (phaseEmb_injective n).ne
    have hu : P.u 1 (e none) ≠ 0 := by
      have hh : MvPowerSeries.constantCoeff (P.u 1 (e none)) ≠ 0 := ht.first
      exact fun he' => hh (by rw [he',map_zero])
    rw [h.line 1 (by decide),Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact fun h' => (mul_ne_zero hne hu) (add_left_cancel (h'.symm.trans (add_zero _).symm))

end Ivrii.Formal

