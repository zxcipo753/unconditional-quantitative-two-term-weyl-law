module
public import TwoTermWeylLawLean.R9Ivrii.OverlapSheet

/-! # Four consecutive marks in a five-reflection identity -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n}
    {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

theorem four_fields (h : Valid 4 P) (hs : Start P e b) (ht : Start (P.suffix 1) a c)
    (hu : Start ((P.suffix 1).suffix 1) f d)
    (hv : Start (((P.suffix 1).suffix 1).suffix 1) k t) :
    (pathField ℂ φ b 4 P).toSubfield =
      singleField P b ⊔ (singleField (P.suffix 1) c ⊔
      (singleField ((P.suffix 1).suffix 1) d ⊔ singleField (((P.suffix 1).suffix 1).suffix 1) t)) := by
  have h3 := h.suffix (by decide : 1+3 ≤ 4)
  have h2 := h3.suffix (by decide : 1+2 ≤ 3)
  rw [pathField_split_C n h (by decide : 1 ≤ 4) hs.first hs.chart ht.first ht.chart]
  change _ ⊔ (pathField ℂ φ c 3 (P.suffix 1)).toSubfield = _
  rw [pathField_split_C n h3 (by decide : 1 ≤ 3) ht.first ht.chart hu.first hu.chart]
  change _ ⊔ (_ ⊔ (pathField ℂ φ d 2 ((P.suffix 1).suffix 1)).toSubfield) = _
  rw [pathField_split_C n h2 (by decide : 1 ≤ 2) hu.first hu.chart hv.first hv.chart]
  rfl

theorem five_window (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (hne : action 5 P g ≠ 0) (ht : Start (P.suffix 1) a c)
    (hu : Start ((P.suffix 1).suffix 1) f d)
    (hv : Start (((P.suffix 1).suffix 1).suffix 1) k t)
    (hb : HighMirror (P.graph 1)) (hc : HighMirror (P.graph 2))
    {T : Subfield (PhaseAlg n)}
    (hd : SheetInside 3 (singleField ((P.suffix 1).suffix 1) d)
      (singleField ((P.suffix 1).suffix 1) d ⊔ singleField (((P.suffix 1).suffix 1).suffix 1) t) T) :
    singleField (P.suffix 1) c ≤ T := by
  obtain ⟨e,b,he,ha,hj⟩ := h.full
  have hs : Start P e b := ⟨he,ha,hj⟩
  have h1 := h.prefix (by decide : 1 ≤ 5)
  have h2 := h.suffix (by decide : 1+2 ≤ 5)
  have hB := h2.prefix (by decide : 1 ≤ 2)
  obtain ⟨F,hz,hir,hdeg,_⟩ := h1.contact_equation (five_algebraic hn h hi hne 0 (by decide))
  have hA : SizedSheet 2 a (phaseEmb n ∘ c) (singleField P b) :=
    h1.algebraic_outgoing hs ht ⟨F,hz,hir,hdeg⟩
  have hind : AlgebraicIndependent ℂ (phaseEmb n ∘ c) :=
    ((independent_of_jacobian ht.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hz' := scale_square («ι» := φ) (phaseEmb_injective n)
    ht.first (fun i => (ht.chart i).1) (hB.unit 0 (Nat.zero_le _))
  obtain ⟨S,ho,_,hab,_⟩ := hA.shared (hB.high_sheet ht hb) le_rfl hind hz'
  obtain ⟨hcb,hbc,_⟩ := high_link h2 ht hu hb hc
  have hx := orientation_at_cut_C (q := 4) hn h hi hne hs (by decide : 1 ≤ 4) a
  rw [four_fields (h.prefix (by decide)) hs ht hu hv] at hx
  refine overlap_forces hab ?_ ho hbc hcb hd ?_ hx
  · intro heq
    apply five_head_essential hn h hi hne hs ht
    exact (le_sup_left.trans heq.ge).trans
      (show singleField (P.suffix 1) c ≤ (pathField ℂ φ c 3 (P.suffix 1)).toSubfield from
        path_mono _ _ _ (by decide : 1 ≤ 3))
  · exact line_le_path ((scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
      ht.first (fun i => (ht.chart i).1)).square (hB.unit 0 (Nat.zero_le _)))

theorem shared_link (h : Valid 2 P) (hs : Start P e b) (ht : Start (P.suffix 1) a c)
    (hl : HighMirror (P.graph 0)) (hr : HighMirror (P.graph 1)) :
    let H := singleField P b
    let L := singleField (P.suffix 1) c
    ∃ T : Subfield (PhaseAlg n), scale φ (P.u 1) a ∉ T ∧ H ⊔ L ≤ T ∧
      SheetInside 3 L (H ⊔ L) T ∧ SheetInside 3 H (H ⊔ L) T := by
  have hv := h.suffix (by decide : 1+1 ≤ 2)
  have h₀ : SizedSheet 4 a (phaseEmb n ∘ c) (singleField P b) :=
    (h.prefix (by decide : 1 ≤ 2)).high_outgoing hs ht hl
  have hc : AlgebraicIndependent ℂ (phaseEmb n ∘ c) :=
    ((independent_of_jacobian ht.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hz := scale_square («ι» := φ) (phaseEmb_injective n)
    ht.first (fun i => (ht.chart i).1) (hv.unit 0 (Nat.zero_le _))
  exact h₀.shared (hv.high_sheet ht hr) (by decide) hc hz

end Ivrii.Formal
