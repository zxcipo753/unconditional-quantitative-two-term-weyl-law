module
public import TwoTermWeylLawLean.R9Ivrii.FivePrefix
public import TwoTermWeylLawLean.R9Ivrii.SheetCollision

/-! # The discriminant obstruction on the high-degree prefix of a five-step word -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n}
    {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

def singleField (P : Path n) (c : Vars n → R n) :=
  (pathField ℂ φ c 1 P).toSubfield

theorem high_link (h : Valid 2 P) (hs : Start P e b) (ht : Start (P.suffix 1) a c)
    (hl : HighMirror (P.graph 0)) (hr : HighMirror (P.graph 1)) :
    let H := singleField P b
    let L := singleField (P.suffix 1) c
    let z := scale φ (P.u 1) a
    SheetOver L (H ⊔ L) z ∧ SheetOver H (H ⊔ L) z ∧ z^2 ∈ L ∧ z^2 ∈ H := by
  have hv := h.suffix (by decide : 1+1 ≤ 2)
  have h₀ := (h.prefix (by decide : 1 ≤ 2)).high_outgoing hs ht hl
  have h₁ := hv.high_sheet ht hr
  have hc : AlgebraicIndependent ℂ (phaseEmb n ∘ c) :=
    ((independent_of_jacobian ht.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hz := scale_square («ι» := φ) (phaseEmb_injective n)
    ht.first (fun i => (ht.chart i).1) (hv.unit 0 (Nat.zero_le _))
  have hsq := (scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
    ht.first (fun i => (ht.chart i).1)).square (hv.unit 0 (Nat.zero_le _))
  refine ⟨h₀.over h₁ hc hz,?_,line_le_path hsq,?_⟩
  · rw [sup_comm]
    exact h₁.over h₀ hc hz
  · unfold singleField
    rw [pathField_reverse_C n (h.prefix (by decide : 1 ≤ 2)) hs.first hs.chart ht.first ht.chart]
    exact line_le_path hsq

def PrefixSigns (P : Path n) : Prop :=
  ∀ (e a f k : Axes n) (b c d t : Vars n → R n), Start P e b →
    Start (P.suffix 1) a c → Start ((P.suffix 1).suffix 1) f d →
    Start (((P.suffix 1).suffix 1).suffix 1) k t →
    let A := singleField P b
    let B := singleField (P.suffix 1) c
    let C := singleField ((P.suffix 1).suffix 1) d
    let D := singleField (((P.suffix 1).suffix 1).suffix 1) t
    MatchingSigns B (A ⊔ B) (B ⊔ C) ∨ MatchingSigns C (C ⊔ D) (B ⊔ C)

theorem five_prefix_signs (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (hne : action 5 P g ≠ 0) (hg : ∀ i < 4, HighMirror (P.graph i)) : PrefixSigns P := by
  intro e a f k b c d t hs ht hu hv
  have h4 := h.prefix (by decide : 4 ≤ 5)
  have h3 := h4.suffix (by decide : 1+3 ≤ 4)
  have h2 := h3.suffix (by decide : 1+2 ≤ 3)
  have hm := h3.prefix (by decide : 2 ≤ 3)
  obtain ⟨ab,_,hz,_⟩ := high_link (h4.prefix (by decide)) hs ht (hg 0 (by decide)) (hg 1 (by decide))
  obtain ⟨cb,bc,_⟩ := high_link hm ht hu (hg 1 (by decide)) (hg 2 (by decide))
  obtain ⟨_,dc,_,hv'⟩ := high_link h2 hu hv (hg 2 (by decide)) (hg 3 (by decide))
  apply four_sign_obstruction ab bc cb dc hz hv'
  · have hx := two_marks_nonsquare_C hn hm ht
    rw [pathField_split_C n hm (by decide : 1 ≤ 2) ht.first ht.chart hu.first hu.chart] at hx
    exact hx
  · have hx := orientation_at_cut_C (q := 4) hn h hi hne hs (by decide : 1 ≤ 4) a
    rw [pathField_split_C n h4 (by decide : 1 ≤ 4) hs.first hs.chart ht.first ht.chart] at hx
    change _ ∈ _ ⊔ (pathField ℂ φ c 3 (P.suffix 1)).toSubfield at hx
    rw [pathField_split_C n h3 (by decide : 1 ≤ 3) ht.first ht.chart hu.first hu.chart] at hx
    change _ ∈ _ ⊔ (_ ⊔ (pathField ℂ φ d 2 ((P.suffix 1).suffix 1)).toSubfield) at hx
    rw [pathField_split_C n h2 (by decide : 1 ≤ 2) hu.first hu.chart hv.first hv.chart] at hx
    exact hx

end Ivrii.Formal

namespace Ivrii
open Formal

theorem theoremB_iff_five_signs_and_long :
    TheoremB ↔ ∀ n, 1 ≤ n → ∀ q, 4 ≤ q → ∀ (P : Formal.Path n) g,
      RemainingPath q P g → (q = 4 → (∀ i < 4, HighMirror (P.graph i)) ∧ PrefixSigns P) →
      action (q+1) P g = 0 := by
  rw [theoremB_iff_high_five_and_long]
  refine ⟨fun h n hn q hq P g hr hp => h n hn q hq P g hr (fun he => (hp he).1),?_⟩
  intro h n hn q hq P g hr hp
  by_contra hne
  apply hne (h n hn q hq P g hr ?_)
  rintro rfl
  exact ⟨hp rfl,five_prefix_signs hn hr.valid hr.closes hne (hp rfl)⟩

end Ivrii
