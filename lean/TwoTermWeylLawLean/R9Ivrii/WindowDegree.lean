module
public import TwoTermWeylLawLean.R9Ivrii.MiddleField

/-! # Degree tests for an essential four-mark interval -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

variable {u v w y : ℕ}
variable (h : Window P u v w y) (hn : 1 ≤ n)
    (hs : Start P e b) (ht : Start (P.suffix 1) a c)
    (hu : Start (Path.suffix (P.suffix 1) 1) f d)
    (hv : Start (Path.suffix (Path.suffix (P.suffix 1) 1) 1) k t)
local notation "A" => singleField P b
local notation "B" => singleField (P.suffix 1) c
local notation "C" => singleField (Path.suffix (P.suffix 1) 1) d
local notation "D" => singleField (Path.suffix (Path.suffix (P.suffix 1) 1) 1) t
local notation "z" => scale φ (P.u 2) f
include h ht hu in
theorem Window.middle_square : z^2 ∈ B ∧ z^2 ∈ C := by
  have h1 := h.valid.suffix (by decide : 1+1 ≤ 4)
  have h2 := h.valid.suffix (by decide : 2+1 ≤ 4)
  have hx := (scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
    hu.first (fun i => (hu.chart i).1)).square (h2.unit 0 (Nat.zero_le _))
  refine ⟨?_,line_le_path hx⟩
  unfold singleField
  rw [pathField_reverse_C n h1 ht.first ht.chart hu.first hu.chart]
  exact line_le_path hx

include h ht hu in
theorem Window.unequal (hw : w < v) :
    Wing B C z w ∧ Wing C B z v ∧
    ∃ T, FiniteNormal B T ∧ z ∉ T ∧ B ⊔ C ≤ T ∧ SheetInside v C (B ⊔ C) T := by
  have h1 := h.valid.suffix (by decide : 1+1 ≤ 4)
  have h2 := (h.valid.suffix (by decide : 1+2 ≤ 4)).suffix (by decide : 1+1 ≤ 2)
  have ha := RankedMark.outgoing (P := P.suffix 1) h.second h1 ht hu
  have hb := RankedMark.sheet (P := (P.suffix 1).suffix 1) h.third h2 hu
  have hc := ((independent_of_jacobian hu.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hz := scale_square («ι» := φ) (phaseEmb_injective n) hu.first (fun i => (hu.chart i).1)
    (h2.unit 0 (Nat.zero_le _))
  obtain ⟨T,ho,hle,_,hn',⟨N,δ,s,hs'⟩,U,ε,r,hr⟩ := hb.unequal ha h.third.lower hw hc hz
  rw [sup_comm] at r hle
  exact ⟨⟨N,δ,s,fun hx => ho (hs' hx)⟩,⟨U,ε,r,fun hx => ho (hr hx)⟩,
    T,hn',ho,hle,.inr ⟨_,_,_,le_rfl,r,hr⟩⟩

include h hs ht hu hv in
theorem Window.contains : z ∈ A ⊔ (B ⊔ (C ⊔ D)) := by
  have hx := h.recovery.scale_at h.valid hs (by decide : 2 ≤ 4) f
  rwa [four_fields h.valid hs ht hu hv] at hx

include h hn hs ht hu hv in
theorem Window.light_front (hl : u ≤ 3) (hy : 4 ≤ y) (hw : w < y)
    (hb : Wing C B z v) (hB : 4 ≤ v) : False := by
  obtain ⟨_,_,s,_⟩ := h.right hu hv hw
  obtain ⟨_,_,t',_⟩ := hb
  have hd := s.across t' (by omega) hB (fun he => (h.essential hn hs ht hu hv).2
    ((le_sup_left.trans he).trans le_sup_right))
  have h3 := h.valid.suffix (by decide : 1+3 ≤ 4)
  have h2 := h3.prefix (by decide : 2 ≤ 3)
  have hh := h3.suffix (by decide : 1+2 ≤ 3)
  have hd' : DegreeAtLeast (marked (P.suffix 1) c 2) (marked (P.suffix 1) c 3) (y-1) := by
    rw [marked,marked,pathField_split_C n h2 (by decide : 1 ≤ 2) ht.first ht.chart hu.first hu.chart,
      pathField_split_C n h3 (by decide : 1 ≤ 3) ht.first ht.chart hu.first hu.chart]
    change DegreeAtLeast (B ⊔ C) (B ⊔ (pathField ℂ φ d 2 ((P.suffix 1).suffix 1)).toSubfield) _
    rw [pathField_split_C n hh (by decide : 1 ≤ 2) hu.first hu.chart hv.first hv.chart]
    rw [sup_assoc D C,sup_comm B C,sup_left_idem,sup_comm D,sup_comm C B,sup_assoc B] at hd
    exact hd
  have hp := fun i (hi : i < 2) => h.alg (1+i) (by omega)
  have hdif : DifferentMarks (P.suffix 1) := by
    intro a' c' f' d' h1 h2' he
    have heq : B = C := by
      have hh' {Q : Path n} {l j : Axes n} {p r : Vars n → R n} (v' : Valid 1 Q)
          (sp : Start Q l p) (sr : Start Q j r) : singleField Q p = singleField Q r := by
        obtain ⟨k',u',h0,hc,_⟩ := v'.full_at 1 le_rfl
        unfold singleField
        rw [pathField_reverse_C n v' sp.first sp.chart h0 hc,pathField_reverse_C n v' sr.first sr.chart h0 hc]
      exact (hh' (h2.prefix (by decide)) ht h1).trans (he.trans (hh' (hh.prefix (by decide)) h2' hu))
    exact t'.simple.1.ne (by rw [heq,sup_idem])
  have H := ht.algebraic_pair hn h2 hp (hdif.grows h2 ht hp)
  have hk : (P.suffix 1).u 2 (a none) ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ha⟩ := H
    exact fun he => ha.1 (by rw [Function.comp_apply,he,map_zero])
  obtain ⟨F,_,_,he,hz,hg⟩ := h.last.equation
  have H' := H.step hn h3 ht (h3.pass_degree ht hk hz hg hd' (by omega))
  exact (H'.prepend hn h.valid ht hs (h.first.light hl)).exclude
    (scale_at_earlier_cut (PhaseFrac n) hs h.valid (by decide : 1 ≤ 4)
      (h.recovery.at_start h.valid hs) a)

end Ivrii.Formal
