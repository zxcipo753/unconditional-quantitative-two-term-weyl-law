module
public import TwoTermWeylLawLean.R9Ivrii.TwoLightEnds

/-! # Primitivity of the entire marked field of a nonlinear algebraic contact -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc

variable {M : Type} [Field M] {K H : Subfield M} {N : IntermediateField K M} {m n : ℕ}

/-- Every element outside the base generates the whole field. -/
def SimpleExtension (K H : Subfield M) : Prop :=
  K < H ∧ ∀ y ∈ H, y ∉ K → H ≤ insertRoot K y

theorem sheet_simple [FiniteDimensional K N] [IsGalois K N] (x : Fin m → N)
    (hx : Function.Injective x) (hs : ∀ (σ : N ≃ₐ[K] N) i, σ (x i) ∈ Set.range x)
    (hp : ∀ i j k l, i ≠ j → k ≠ l → ∃ σ : N ≃ₐ[K] N, σ (x i) = x k ∧ σ (x j) = x l)
    (a b : Fin m) (hab : a ≠ b) : SimpleExtension K (insertRoot K (x a).val) := by
  have hK : K ≤ N.toSubfield := fun _ h => N.algebraMap_mem ⟨_,h⟩
  refine ⟨lt_of_le_not_ge (le_insertRoot _ _) ?_, ?_⟩
  · intro he
    obtain ⟨σ,hσ,_⟩ := hp a b b a hab hab.symm
    have h : σ (x a) = x a := σ.commutes ⟨_,he (root_mem _ _)⟩
    exact hab (hx (h.symm.trans hσ))
  intro y hy hy'
  let z : N := ⟨y,insertRoot_le hK (x a).2 hy⟩
  have hz := (sheet_stabilizer (x a) z).mp hy
  apply insertRoot_le (le_insertRoot _ _)
  apply (sheet_stabilizer z (x a)).mpr
  intro σ hσ
  obtain ⟨i,hi⟩ := hs σ a
  by_contra hne
  have hai : a ≠ i := by rintro rfl; exact hne hi.symm
  have hf : z ∈ (⊥ : IntermediateField K N) := by
    rw [← IsGalois.fixedField_top, IntermediateField.mem_fixedField_iff]
    intro τ _
    obtain ⟨j,hj⟩ := hs τ a
    by_cases haj : a = j
    · exact hz τ (haj.symm ▸ hj.symm)
    obtain ⟨ρ,hρ,hρ'⟩ := hp a i a j hai haj
    have hr := hz ρ hρ
    have hh : (τ.trans ((σ.trans ρ).symm)) (x a) = x a := by
      rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply, ← hi, hρ', hj]
    have hz' := hz _ hh
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply, hσ, hr] at hz'
    exact hz'
  obtain ⟨w,hw⟩ := IntermediateField.mem_bot.mp hf
  exact hy' ((show (w : M) = y from congrArg Subtype.val hw) ▸ w.2)

theorem SimpleExtension.eq_of_le {E : Subfield M} (h : SimpleExtension K H)
    (he : K < E) (hle : E ≤ H) : H = E := by
  obtain ⟨y,hy,hy'⟩ := Set.exists_of_ssubset (show (K : Set M) ⊂ E from he)
  exact le_antisymm ((h.2 y (hle hy) hy').trans (insertRoot_le he.le hy)) hle

variable {P : Path n} {e a : Axes n} {c b : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

theorem Valid.simple_contact (h : Valid 1 P) (hs : Start P e c)
    (ha : ¬ (P.graph 0).nonalgebraic) (hn : ¬ IsHyperplaneStep P 0) :
    SimpleExtension (lineField ℂ φ c).toSubfield (pathField ℂ φ c 1 P).toSubfield := by
  have hv := independent_of_jacobian hs.jac
  have hl := incident_shift_coordinates h hs.chart
  obtain ⟨F,hz,hir,hd,_⟩ := (h.incidence 0 Nat.one_pos).contact_degree
    (fun i => (hl i).2) hv ha hn
  have he : (complexifyPoly (Axis n) F).totalDegree = F.totalDegree := by
    unfold complexifyPoly MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective F Complex.ofRealHom.injective]
  have hc : AlgebraicIndependent ℂ (phaseEmb n ∘ c) :=
    (hv.map' (phaseEmb_injective n)).extendScalars ℂ
  have hy := (h.incidence 0 Nat.one_pos).section_root (fun i => (hl i).2) hz
  obtain ⟨hfin,hgal,x,hx,h0,_,hsec,hpair⟩ := section_sheets e hc hir (by omega) hy
  rw [h.one_sheet hs ha, ← h0]
  exact sheet_simple x hx hsec hpair ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)

theorem Valid.simple_outgoing (h : Valid 1 P) (hs : Start P e c)
    (ht : Start (P.suffix 1) a b) (ha : ¬ (P.graph 0).nonalgebraic)
    (hn : ¬ IsHyperplaneStep P 0) :
    SimpleExtension (lineField ℂ φ b).toSubfield (pathField ℂ φ c 1 P).toSubfield := by
  rw [pathField_reverse_C n h hs.first hs.chart ht.first ht.chart]
  exact h.back.simple_contact (show Start (P.back 1) a b from ⟨ht.first,ht.chart,ht.jac⟩) ha hn

/-- If one of two adjacent nonlinear algebraic markings is determined by
the other, the two individual marked fields coincide on the common line. -/
theorem Valid.equal_pair (h : Valid 2 P) (hs : Start P e c)
    (ht : Start (P.suffix 1) a b)
    (ha : ∀ i < 2, ¬ (P.graph i).nonalgebraic) (hn : ∀ i < 2, ¬ IsHyperplaneStep P i)
    (he : cut (PhaseFrac n) c P 2 = cut (PhaseFrac n) c P 1) :
    (pathField ℂ φ c 1 P).toSubfield = (pathField ℂ φ b 1 (P.suffix 1)).toSubfield := by
  have h₀ := (h.prefix (by decide : 1 ≤ 2)).simple_outgoing hs ht
    (ha 0 (by decide)) (hn 0 (by decide))
  have h₁ := (h.suffix (by decide : 1+1 ≤ 2)).simple_contact ht
    (ha 1 (by decide)) (hn 1 (by decide))
  apply h₀.eq_of_le h₁.1
  have h' : (pathField ℂ φ c 2 P).toSubfield = (pathField ℂ φ c 1 P).toSubfield := by
    rw [pathField_complex_eq, pathField_complex_eq]
    exact congrArg (complexifySubfield n) he
  rw [pathField_split_C n h (by decide : 1 ≤ 2) hs.first hs.chart ht.first ht.chart] at h'
  exact sup_eq_left.mp h'

end Ivrii.Formal
