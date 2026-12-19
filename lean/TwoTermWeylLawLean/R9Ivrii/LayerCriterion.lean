module
public import TwoTermWeylLawLean.R9Ivrii.StableWord

/-! # Recognizing layers and allowing two initial algebraic contacts -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc RegularWord
variable {n q r : ℕ} {P : Path n} {g : Motion n} {e a : Axes n} {b c : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

theorem SeparateSection.layer (hp : SeparateSection P b q) (h : Valid (q+1) P)
    (hs : Start P e b) : TowerLayer P b q := by
  obtain ⟨a,v,G,ht,hz,hir,hd,hdis⟩ := hp
  have hv := h.suffix (le_refl (q+1))
  obtain ⟨δ,s⟩ := hv.symmetric_contact ht hz hir (by omega)
  have hk : (lineField ℂ φ v).toSubfield ≤ (pathField ℂ φ b q P).toSubfield := by
    rw [lineField_complex_eq,pathField_complex_eq]
    exact complexifySubfield_mono n (ray_field_le_prefix (PhaseFrac n) h hs.first hs.chart hs.jac
      ht.first (incident_shift_coordinates h (a := a) (b := v) ht.chart) ht.jac)
  right
  right
  unfold marked
  rw [pathField_split_C n h (Nat.le_succ _) hs.first hs.chart ht.first ht.chart,
    Nat.add_sub_cancel_left,sup_comm]
  exact ⟨_,_,_,hd,s.base_change hk hdis⟩

theorem formal_stable_pair (hn : 1 ≤ n) (h : Valid (q+3) P)
    (hi : IdentityOnLines (q+3) P g) (ht : Start (P.suffix 1) a c)
    (ha : HighMirror (P.graph 0))
    (hb : ¬ PlaneOrNonalgebraic (P.graph 1) (P.p 2))
    (hl : ∀ i, 1 ≤ i → i < q+1 → TowerLayer (P.suffix 1) c i) :
    action (q+3) P g = 0 := by
  obtain ⟨e,b,he,hb',hj⟩ := h.full
  have hs : Start P e b := ⟨he,hb',hj⟩
  have hv := h.suffix (by omega : 1+(q+1) ≤ q+3)
  have h1 := hv.prefix (by omega : 1 ≤ q+1)
  obtain ⟨F,hz,hi',hd,_⟩ := h1.contact_equation hb
  have h0 := h.prefix (by omega : 1 ≤ q+3)
  have hc : AlgebraicIndependent ℂ (phaseEmb n ∘ c) :=
    ((independent_of_jacobian ht.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hz' := scale_square («ι» := φ) (phaseEmb_injective n)
    ht.first (fun i => (ht.chart i).1) (h1.unit 0 (Nat.zero_le _))
  have hA := (h0.high_outgoing hs ht ha).over_algebraic
    (h1.algebraic_sheet ht ⟨F,hz,hi',hd⟩) hc hz'
  have hsq := (scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
    ht.first (fun i => (ht.chart i).1)).square (h1.unit 0 (Nat.zero_le _))
  have htower := tower_layers hv ht (by omega : 1 ≤ q+1) hl
  have ho : scale φ (P.u 1) a ∉ marked (P.suffix 1) c 1 := by
    intro hx
    apply two_marks_nonsquare_C hn (h.suffix (by omega : 1+2 ≤ q+3)) ht
    exact path_mono _ _ _ (by decide : 1 ≤ 2) hx
  by_contra hne
  have hx := orientation_at_cut_C (q := q+2) hn h hi hne hs (by omega : 1 ≤ q+2) a
  rw [pathField_split_C n (h.prefix (Nat.le_succ _)) (by omega : 1 ≤ q+2) he hb' ht.first ht.chart,
    show q+2-1 = q+1 by omega] at hx
  apply htower.exclude hA (line_le_path hsq) ho
  exact sup_le_sup_right (le_sup_left : (pathField ℂ φ b 1 P).toSubfield ≤
    (pathField ℂ φ b 1 P).toSubfield ⊔ marked (P.suffix 1) c 1) _ hx

theorem formal_separate_tail (hn : 1 ≤ n) (h : Valid (q+2) P)
    (hi : IdentityOnLines (q+2) P g) (ht : Start (P.suffix 1) a c)
    (ha : ¬ PlaneOrNonalgebraic (P.graph 0) (P.p 1))
    (hl : ∀ i < q, (P.graph (1+i)).nonalgebraic ∨ SeparateSection (P.suffix 1) c i) :
    action (q+2) P g = 0 := by
  apply formal_stable_tail hn h hi ht ha
  intro i hle
  rcases hl i hle with hf|hs
  · exact .inl hf
  exact hs.layer (h.suffix (by omega : 1+(i+1) ≤ q+2)) ht

end Ivrii.Formal
