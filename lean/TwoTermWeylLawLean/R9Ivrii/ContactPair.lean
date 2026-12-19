module
public import TwoTermWeylLawLean.R9Ivrii.ContactSplit

/-! # Two marked intersections of one irreducible section -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open Polynomial Equiv NullArc

variable {M : Type} [Field M] {K : Subfield M} {N : IntermediateField K M}
    {m n : ℕ}

theorem symSplitPair_of_sheet_action [FiniteDimensional K N] [IsGalois K N]
    (hm : 3 ≤ m) (x : Fin m → N) (hx : Function.Injective x)
    (ρ : (N ≃ₐ[K] N) ≃* Perm (Fin m))
    (hs : ∀ σ i, σ (x i) = x (ρ σ i)) :
    SymSplitPair K (insertRoot K (x ⟨0,by omega⟩ : M)) (insertRoot K (x ⟨1,by omega⟩ : M))
      N.toSubfield m ((Matrix.vandermonde x).det.val ^ 2) := by
  have hn : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have hl : K ≤ N.toSubfield := fun y hy => N.algebraMap_mem ⟨y,hy⟩
  refine ⟨hm, le_insertRoot _ _, le_insertRoot _ _, insertRoot_le hl (x _).2,
    insertRoot_le hl (x _).2, sheet_sign_sq x ρ hs, pow_ne_zero 2 (fun h => hn (Subtype.ext h)), ?_⟩
  change FiniteDimensional K N ∧ IsGalois K N ∧ _
  have hf (z : N) (i : Fin m) : z.val ∈ insertRoot K (x i).val ↔
      ∀ σ : N ≃ₐ[K] N, ρ σ i = i → σ z = z := by
    rw [sheet_stabilizer (x i) z]
    simp only [hs,hx.eq_iff]
  exact ⟨inferInstance,inferInstance,ρ,x,_,hx,hs,hn,rfl,fun σ => sheet_sign x σ _ (hs σ),
    fun z => hf z _,fun z => hf z _⟩

theorem roots_numbered_pair {f : K[X]} [IsSplittingField K N f] (hf : f.Separable)
    (hm : f.natDegree = m) (i j : Fin m) (hij : i ≠ j) {y z : M}
    (hy : aeval y f = 0) (hz : aeval z f = 0) (hne : y ≠ z) :
    ∃ x : Fin m → N, Function.Injective x ∧ (x i).val = y ∧ (x j).val = z ∧
      (∀ a : N, aeval a f = 0 ↔ a ∈ Set.range x) ∧ Algebra.adjoin K (Set.range x) = ⊤ := by
  classical
  obtain ⟨x,hx,hi,hr,hg⟩ := roots_numbered (N := N) hf hm i hy
  have ha : z ∈ N := by
    rw [(IntermediateField.isSplittingField_iff.mp (inferInstance : IsSplittingField K N f)).2]
    exact IntermediateField.subset_adjoin _ _ ((mem_rootSet_of_ne hf.ne_zero).mpr hz)
  let a : N := ⟨z,ha⟩
  have hroot : aeval a f = 0 := by
    apply (show Function.Injective (N.val : N →ₐ[K] M) from N.val.injective)
    rw [← aeval_algHom_apply,map_zero]
    exact hz
  obtain ⟨k,hk⟩ := (hr a).mp hroot
  have hik : i ≠ k := fun he => hne (hi.symm.trans (congrArg Subtype.val
    ((congrArg x he).trans hk)))
  let s := swap j k
  have hrg : Set.range (x ∘ s) = Set.range x := by
    rw [Set.range_comp, s.surjective.range_eq, Set.image_univ]
  exact ⟨x ∘ s,hx.comp s.injective,by simp [s,swap_apply_of_ne_of_ne hij hik,hi],
    by simp [s,hk,a],by rw [hrg]; exact hr,by rw [hrg]; exact hg⟩

variable [Algebra ℂ M] {c : Vars n → M} {F : MvPolynomial (Axis n) ℂ}

theorem cubic_section_pair [IsAlgClosed M] (e : Axes n)
    (hc : AlgebraicIndependent ℂ c) (hF : Irreducible F)
    (hd : F.totalDegree = 3) {y z : M} (hy : (lineSectionPolyC e c F).eval y = 0)
    (hz : (lineSectionPolyC e c F).eval z = 0) (hne : y ≠ z) :
    let K := (sectionBase c).toSubfield
    ∃ δ, SymSplitPair K (insertRoot K y) (insertRoot K z)
      (sectionClosure e c F).toSubfield 3 δ := by
  intro K
  let f := lineSectionPolyC e (sectionCoords c) F
  have hf : Irreducible f ∧ f.natDegree = F.totalDegree :=
    lineSectionPolyC_irreducible e hc hF (by omega)
  have hsep : f.Separable := hf.1.separable
  let N := IntermediateField.adjoin (sectionBase c) (f.rootSet M)
  let _ : IsSplittingField (sectionBase c) N f :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let _ : FiniteDimensional (sectionBase c) N := IsSplittingField.finiteDimensional N f
  let _ : IsGalois (sectionBase c) N := IsGalois.of_separable_splitting_field hsep
  let _ : IsSplittingField K (show IntermediateField K M from N) f :=
    (inferInstance : IsSplittingField (sectionBase c) N f)
  obtain ⟨x,hx,h0,h1,hr,hg⟩ := roots_numbered_pair (K := K) (N := N) (f := f) hsep
    (hf.2.trans hd) 0 1 (by decide) ((section_aeval e c F y).trans hy)
    ((section_aeval e c F z).trans hz) hne
  have root (i) : aeval (x i) f = 0 := (hr _).mpr (Set.mem_range_self i)
  obtain ⟨ρ,hρ⟩ := small_symmetric (by decide) le_rfl x hx hg
    (fun σ i => (hr _).mp ((aeval_algHom_apply σ (x i) f).trans
      ((congrArg σ (root i)).trans (map_zero σ))))
    (fun i j k l hij hkl => section_pair_in_field e hc hF (by omega) N _ _ _ _
      (root i) (root j) (root k) (root l) (hx.ne hij) (hx.ne hkl))
  let _ : FiniteDimensional K (show IntermediateField K M from N) :=
    (inferInstance : FiniteDimensional (sectionBase c) N)
  let _ : IsGalois K (show IntermediateField K M from N) :=
    (inferInstance : IsGalois (sectionBase c) N)
  rw [← h0, ← h1]
  exact ⟨_,symSplitPair_of_sheet_action (K := K) (N := N) le_rfl x hx ρ hρ⟩

variable {P : Path n} {a e : Axes n} {v b : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

/-- At the shared cut between two distinct hits of the same cubic the
two individual marked fields are the stabilizers of different sheets. -/
theorem Valid.cubic_pair (h : Valid 2 P) (hs : Start P a v) (ht : Start (P.suffix 1) e b)
    {G : MvPolynomial (Axis n) ℝ} (hz : MvPolynomial.aeval (P.graph 0).plot G = 0)
    (hz' : MvPolynomial.aeval (P.graph 1).plot G = 0)
    (hir : Irreducible (complexifyPoly (Axis n) G)) (hd : G.totalDegree = 3)
    (hne : P.travel 1 ≠ 0) :
    ∃ δ, SymSplitPair (lineField ℂ φ b).toSubfield (pathField ℂ φ v 1 P).toSubfield
      (pathField ℂ φ b 1 (P.suffix 1)).toSubfield
      (sectionClosure e (phaseEmb n ∘ b) (complexifyPoly (Axis n) G)).toSubfield 3 δ := by
  have ha (i : ℕ) (h0 : MvPolynomial.aeval (P.graph i).plot G = 0) :
      ¬ (P.graph i).nonalgebraic := by
    intro hi
    exact hir.ne_zero (by rw [(algebraicIndependent_iff.mp hi) G h0,map_zero])
  have he : (complexifyPoly (Axis n) G).totalDegree = 3 := by
    unfold complexifyPoly MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective G Complex.ofRealHom.injective]
    exact hd
  have hc : AlgebraicIndependent ℂ (phaseEmb n ∘ b) :=
    ((independent_of_jacobian ht.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have h0 := h.prefix (by decide : 1 ≤ 2)
  have h1 := h.suffix (by decide : 1+1 ≤ 2)
  rw [pathField_reverse_C n h0 hs.first hs.chart ht.first ht.chart,
    h0.back.one_sheet (show Start (P.back 1) e b from ⟨ht.first,ht.chart,ht.jac⟩) (ha 0 hz),
    h1.one_sheet ht (ha 1 hz')]
  apply cubic_section_pair e hc hir he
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
