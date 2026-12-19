module
public import TwoTermWeylLawLean.R9Ivrii.ContactSplit

/-! # Square classes of individual nonquadric sheets

The action on ordered pairs suffices even in degrees above three.
This avoids a choice of tangent specialization. The argument also
works after adjoining earlier marks disjoint from the splitting field.
-/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open Polynomial NullArc

variable {M : Type} [Field M] {K : Subfield M} {N : IntermediateField K M}
    {m n : ℕ}

private theorem pair_fixed {L A : Type} [Field L] [Field A] [Algebra A L]
    (hm : 3 ≤ m) (x : Fin m → L)
    (hs : ∀ (σ : L ≃ₐ[A] L) i, σ (x i) ∈ Set.range x)
    (hp : ∀ i j k l, i ≠ j → k ≠ l → ∃ σ : L ≃ₐ[A] L, σ (x i) = x k ∧ σ (x j) = x l)
    (p q : A[X]) {w : L} (hw : w = aeval (x ⟨0,by omega⟩) p / aeval (x ⟨0,by omega⟩) q)
    (h2 : ∀ σ : L ≃ₐ[A] L, σ (w ^ 2) = w ^ 2) (σ : L ≃ₐ[A] L) : σ w = w := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let c : Fin m := ⟨2, by omega⟩
  let y (i) := aeval (x i) p / aeval (x i) q
  have act (τ : L ≃ₐ[A] L) (i j) (hij : τ (x i) = x j) : τ (y i) = y j := by
    unfold y
    rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, hij]
  have hab : a ≠ b := by simp [a,b]
  have hac : a ≠ c := by simp [a,c]
  have hbc : b ≠ c := by simp [b,c]
  have signs (i) (hi : a ≠ i) : y i = y a ∨ y i = -y a := by
    obtain ⟨τ,hτ,_⟩ := hp a i i a hi hi.symm
    have he := h2 τ
    change w = y a at hw
    rw [map_pow, hw, act τ _ _ hτ] at he
    exact sq_eq_sq_iff_eq_or_eq_neg.mp he
  have eq : ∃ i j, i ≠ j ∧ y i = y j := by
    rcases signs b hab with hb|hb
    · exact ⟨b,a,hab.symm,hb⟩
    rcases signs c hac with hc|hc
    · exact ⟨c,a,hac.symm,hc⟩
    exact ⟨b,c,hbc,hb.trans hc.symm⟩
  obtain ⟨i,j,hij,h⟩ := eq
  obtain ⟨l,hl⟩ := hs σ a
  change w = y a at hw
  rw [hw, act σ _ _ hl.symm]
  by_cases hl' : l = a
  · rw [hl']
  obtain ⟨τ,hτ,hτ'⟩ := hp i j l a hij hl'
  rw [← act τ _ _ hτ, ← act τ _ _ hτ', h]

theorem pair_preserves [FiniteDimensional K N] [IsGalois K N]
    (hm : 3 ≤ m) (x : Fin m → N)
    (hs : ∀ (σ : N ≃ₐ[K] N) i, σ (x i) ∈ Set.range x)
    (hp : ∀ i j k l, i ≠ j → k ≠ l → ∃ σ : N ≃ₐ[K] N, σ (x i) = x k ∧ σ (x j) = x l) :
    PreservesSquares K (insertRoot K (x ⟨0,by omega⟩).val) := by
  refine ⟨le_insertRoot _ _, fun y hy hy2 => ?_⟩
  have hN : K ≤ N.toSubfield := fun _ h => N.algebraMap_mem ⟨_,h⟩
  let a : Fin m := ⟨0,by omega⟩
  let w : N := ⟨y,insertRoot_le hN (x a).2 hy⟩
  obtain ⟨p,q,he⟩ := (IntermediateField.mem_adjoin_simple_iff K (α := (x a).val) y).mp hy
  have hw : w = aeval (x a) p / aeval (x a) q := by
    apply (show Function.Injective (N.val : N →ₐ[K] M) from N.val.injective)
    rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply]
    exact he
  have h2 (σ : N ≃ₐ[K] N) : σ (w ^ 2) = w ^ 2 := σ.commutes ⟨_,hy2⟩
  have hb : w ∈ (⊥ : IntermediateField K N) := by
    rw [← IsGalois.fixedField_top, IntermediateField.mem_fixedField_iff]
    exact fun σ _ => pair_fixed hm x hs hp p q hw h2 σ
  obtain ⟨z,hz⟩ := IntermediateField.mem_bot.mp hb
  exact (show z.val = y from congrArg Subtype.val hz) ▸ z.2

theorem pair_preserves_over [CharZero K] [FiniteDimensional K N] [IsGalois K N]
    (hm : 3 ≤ m) (x : Fin m → N)
    (hs : ∀ (σ : N ≃ₐ[K] N) i, σ (x i) ∈ Set.range x)
    (hp : ∀ i j k l, i ≠ j → k ≠ l → ∃ σ : N ≃ₐ[K] N, σ (x i) = x k ∧ σ (x j) = x l)
    (E : IntermediateField K M) (hd : N ⊓ E = ⊥) :
    PreservesSquares E.toSubfield (insertRoot E.toSubfield (x ⟨0,by omega⟩).val) := by
  let U := N ⊔ E
  let _ : Algebra E U := (IntermediateField.inclusion (le_sup_right : E ≤ U)).toRingHom.toAlgebra
  obtain ⟨hfin,hgal,r,hr,_⟩ := galois_base_change N E hd
  let L : IntermediateField E.toSubfield M :=
    subfieldToIF (show E.toSubfield ≤ U.toSubfield from fun _ h => (le_sup_right : E ≤ U) h)
  let _ : FiniteDimensional E.toSubfield L := hfin
  let _ : IsGalois E.toSubfield L := hgal
  let v : Fin m → L := fun i => ⟨(x i).val,(le_sup_left : N ≤ U) (x i).2⟩
  have transport (σ : L ≃ₐ[E.toSubfield] L) (i j) (h : r σ (x i) = x j) :
      σ (v i) = v j := Subtype.ext ((hr σ (x i)).symm.trans (congrArg Subtype.val h))
  apply pair_preserves hm v
  · intro σ i
    obtain ⟨j,hj⟩ := hs (r σ) i
    exact ⟨j,(transport σ i j hj.symm).symm⟩
  · intro i j k l hij hkl
    obtain ⟨τ,hτ,hτ'⟩ := hp i j k l hij hkl
    obtain ⟨σ,rfl⟩ := r.surjective τ
    exact ⟨σ,transport σ _ _ hτ,transport σ _ _ hτ'⟩


variable [Algebra ℂ M] {c : Vars n → M} {F : MvPolynomial (Axis n) ℂ}

theorem section_preserves [IsAlgClosed M] (e : Axes n)
    (hc : AlgebraicIndependent ℂ c) (hF : Irreducible F)
    (hd : 3 ≤ F.totalDegree) {y : M} (hy : (lineSectionPolyC e c F).eval y = 0)
    {E : Subfield M} (hle : (sectionBase c).toSubfield ≤ E)
    (hdis : ∀ z ∈ (sectionClosure e c F).toSubfield, z ∈ E → z ∈ sectionBase c) :
    PreservesSquares E (insertRoot E y) := by
  obtain ⟨hfin,hgal,x,_,h0,_,hs,hp⟩ := section_sheets e hc hF (by omega) hy
  have hbot : sectionClosure e c F ⊓ subfieldToIF hle = ⊥ := by
    rw [eq_bot_iff]
    exact fun z hz => IntermediateField.mem_bot.mpr ⟨⟨z,hdis z hz.1 hz.2⟩,rfl⟩
  rw [← h0]
  let _ : CharZero (sectionBase c).toSubfield :=
    (show CharZero (sectionBase c) from charZero_of_injective_algebraMap (algebraMap ℂ (sectionBase c)).injective)
  exact pair_preserves_over hd x hs hp _ hbot

variable {P : Path n} {q : ℕ} {b v : Vars n → R n} {e a : Axes n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

def SeparateSection (P : Path n) (b : Vars n → R n) (q : ℕ) : Prop :=
  ∃ (a : Axes n) (v : Vars n → R n) (G : MvPolynomial (Axis n) ℝ),
    Start (P.suffix q) a v ∧ MvPolynomial.aeval (P.graph q).plot G = 0 ∧
    Irreducible (complexifyPoly (Axis n) G) ∧ 3 ≤ G.totalDegree ∧
    ∀ z ∈ (sectionClosure a (phaseEmb n ∘ v) (complexifyPoly (Axis n) G)).toSubfield,
      z ∈ pathField ℂ φ b q P → z ∈ lineField ℂ φ v

theorem Valid.contact_preserves (h : Valid (q+1) P) (hs : Start P e b)
    (hstep : (P.graph q).nonalgebraic ∨ SeparateSection P b q) :
    PreservesSquares (pathField ℂ φ b q P).toSubfield (pathField ℂ φ b (q+1) P).toSubfield := by
  have hle : (pathField ℂ φ b q P).toSubfield ≤ (pathField ℂ φ b (q+1) P).toSubfield :=
    path_mono _ _ _ (Nat.le_succ q)
  rcases hstep with ha | ⟨a,v,G,ht,hz,hir,hd,hdis⟩
  · refine ⟨hle, fun y hy hy2 => ?_⟩
    exact nonalg_step_closed_C n h hs.first hs.chart hs.jac
      ((h.nonalgebraic_at (Nat.lt_succ_self q)).mp ha) _ hy
      (IsAlgebraic.of_pow (n := 2) (by decide) (algebraic_of_mem hy2))
  have ha : ¬ (P.graph q).nonalgebraic := by
    intro hi
    have h0 := (algebraicIndependent_iff.mp hi) G hz
    exact hir.ne_zero (by rw [h0,map_zero])
  have he : (complexifyPoly (Axis n) G).totalDegree = G.totalDegree := by
    unfold complexifyPoly MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective G Complex.ofRealHom.injective]
  have hc : AlgebraicIndependent ℂ (phaseEmb n ∘ v) :=
    ((independent_of_jacobian ht.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hy := (h.incidence q (Nat.lt_succ_self _)).section_root
    (fun i => (incident_shift_coordinates h (a := a) (b := v) ht.chart i).2) hz
  have hk : (lineField ℂ φ v).toSubfield ≤ (pathField ℂ φ b q P).toSubfield := by
    rw [lineField_complex_eq,pathField_complex_eq]
    exact complexifySubfield_mono n (ray_field_le_prefix (PhaseFrac n) h hs.first hs.chart hs.jac
      ht.first (incident_shift_coordinates h (a := a) (b := v) ht.chart) ht.jac)
  have hp := section_preserves a hc hir (by omega) hy hk hdis
  refine ⟨hle, fun y hy' hy2 => hp.2 y ?_ hy2⟩
  have ht' := (h.suffix (i := q) (k := 1) le_rfl).one_sheet ht ha
  rw [pathField_split_C n h (Nat.le_succ q) hs.first hs.chart ht.first ht.chart,
    Nat.add_sub_cancel_left,ht'] at hy'
  exact (sup_le (le_insertRoot _ _) (insertRoot_le (hk.trans (le_insertRoot _ _)) (root_mem _ _))) hy'

/-- No restriction is imposed on dependencies among the nonalgebraic
marks. Each algebraic section in the prefix is tested against the actual
marked field of the preceding reflections. -/
theorem formal_separate_sections {g : Motion n} (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hs : Start P e b)
    (ha : ∀ i < q, (P.graph i).nonalgebraic ∨ SeparateSection P b i) :
    action (q+1) P g = 0 := by
  have hk (i : ℕ) (hl : i ≤ q) :
      PreservesSquares (lineField ℂ φ b).toSubfield (pathField ℂ φ b i P).toSubfield := by
    induction i with
    | zero => rw [path_zero]; exact .refl _
    | succ i ih =>
      exact (ih (by omega)).trans ((h.prefix (by omega : i+1 ≤ q+1)).contact_preserves hs (ha i hl))
  apply formal_complex_kernel hn h hi (phaseEmb n) (phaseEmb_injective n) hs.first
    (fun i => (hs.chart i).1) (independent_of_jacobian hs.jac) _
    (KernelBound.of_preserves _ (hk q le_rfl))
  apply Supports.close_chart hn h hi (phaseEmb_injective n) hs.first hs.chart _ line_le_path
  exact ContainsMarks.supports (path_contains fun r => ⟨(r : ℂ),phaseEmb_C n r⟩)

end Ivrii.Formal
