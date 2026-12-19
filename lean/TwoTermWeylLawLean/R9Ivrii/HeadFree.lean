module

public import TwoTermWeylLawLean.R9Ivrii.ContactFree
public import TwoTermWeylLawLean.R9Ivrii.ReverseSegment

/-! # Freeness over the tail at the first contact -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc MvPowerSeries

variable {n q : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

theorem Valid.back_head_chart (h : Valid (q+1) P) (ht : Start (P.suffix 1) a b) :
    Start ((P.back (q+1)).suffix q) a b := by
  have hu : ((P.back (q+1)).suffix q).u 0 = P.u 1 := by
    simp [Path.suffix, Path.back]
  refine ⟨hu.symm ▸ (show constantCoeff (P.u 1 (a none)) ≠ 0 from ht.first), ?_, ht.jac⟩
  intro i
  rw [hu]
  cases q with
  | zero => exact ht.chart i
  | succ q =>
    have hp : ((P.back (q+1+1)).suffix (q+1)).p 0 = P.p 2 := by
      simp only [Path.suffix, Path.back, Nat.add_zero, Nat.add_sub_cancel]
      rw [show q+1+1-q = 2 by omega]
    rw [hp]
    exact incident_shift_coordinates (q := 1) (a := a) (b := b)
      (h.prefix (by omega)) ht.chart i

theorem Valid.back_head_field (h : Valid (q+1) P) (hs : Start P e c)
    (ht : Start (P.suffix 1) a b) :
    (pathField ℂ φ b 1 ((P.back (q+1)).suffix q)).toSubfield =
      (pathField ℂ φ c 1 P).toSubfield := by
  rw [pathField_reverse_C n (h.prefix (by omega : 1 ≤ q+1)) hs.first hs.chart ht.first ht.chart,
    path_succ, path_succ, path_zero, path_zero]
  simp [Path.back, Path.suffix]

theorem Valid.back_tail_field (h : Valid (q+1) P) (ht : Start (P.suffix 1) a b)
    {f : Axes n} {d : Vars n → R n} (hr : Start (P.back (q+1)) f d) :
    (pathField ℂ φ d q (P.back (q+1))).toSubfield =
      (pathField ℂ φ b q (P.suffix 1)).toSubfield := by
  rw [pathField_complex_eq, pathField_complex_eq]
  exact congrArg (complexifySubfield n) (congrArg IntermediateField.toSubfield
    (reverse_segment (PhaseFrac n) h (Nat.add_comm 1 q) ht.first ht.chart hr.first hr.chart).symm)

/-- The three fields in the head freeness assertion of the word induction. -/
def HeadFree (P : Path n) (q : ℕ) (c b : Vars n → R n) : Prop :=
  FreeOver (lineField ℂ φ b).toSubfield
    (pathField ℂ φ c 1 P).toSubfield (pathField ℂ φ b q (P.suffix 1)).toSubfield

theorem Valid.free_head_or_redundant (h : Valid (q+1) P) (hs : Start P e c)
    (ht : Start (P.suffix 1) a b) (hna : (P.graph 0).nonalgebraic) :
    HeadFree P q c b ∨
      (pathField ℂ φ c (q+1) P).toSubfield =
        (pathField ℂ φ b q (P.suffix 1)).toSubfield := by
  obtain ⟨f,d,hf,hl,hj⟩ := h.back.full
  have hr : Start (P.back (q+1)) f d := ⟨hf,hl,hj⟩
  have hb : ((P.back (q+1)).graph q).nonalgebraic := by simpa [Path.back]
  have H := h.back.free_or_redundant hr (h.back_head_chart ht) hb
  rw [h.back_head_field hs ht, h.back_tail_field ht hr,
    ← pathField_reverse_C n h hs.first hs.chart hr.first hr.chart] at H
  exact H

theorem Valid.free_head_of_algebraic_tail (h : Valid (q+1) P) (hs : Start P e c)
    (ht : Start (P.suffix 1) a b) (hna : (P.graph 0).nonalgebraic)
    (ha : ∀ i, 0 < i → i < q+1 → ¬ (P.graph i).nonalgebraic) :
    HeadFree P q c b := by
  obtain ⟨f,d,hf,hl,hj⟩ := h.back.full
  have hr : Start (P.back (q+1)) f d := ⟨hf,hl,hj⟩
  have hb : ((P.back (q+1)).graph q).nonalgebraic := by simpa [Path.back]
  have H : FreeCut (PhaseFrac n) d (P.back (q+1)) q := by
    refine hr.first_free h.back ?_ ((h.back.nonalgebraic_at (Nat.lt_succ_self q)).mp hb)
    intro i hi
    rw [← h.back.nonalgebraic_at (by omega : i < q+1)]
    exact ha (q+1-(i+1)) (by omega) (by omega)
  have hh := h.back.free_last hr (h.back_head_chart ht) H
  rw [h.back_head_field hs ht, h.back_tail_field ht hr] at hh
  exact hh

theorem Valid.free_head_pair (h : Valid 2 P) (hs : Start P e c)
    (ht : Start (P.suffix 1) a b) (hna : (P.graph 0).nonalgebraic)
    (hne : P.travel 1 ≠ 0) : HeadFree P 1 c b := by
  obtain ⟨f,d,hf,hl,hj⟩ := h.back.full
  have hr : Start (P.back 2) f d := ⟨hf,hl,hj⟩
  have hh := h.back.free_second hr (h.back_head_chart ht) hna (by simpa [Path.back])
  rw [h.back_head_field hs ht, h.back_tail_field ht hr] at hh
  exact hh


theorem FreeOver.intersection {M : Type} [Field M] [CharZero M] {K H E : Subfield M}
    (h : FreeOver K H E) {x : M} (hx : x ∈ H) (hx' : x ∈ E) : x ∈ K := by
  have hm : x ∈ subfieldToIF h.hKH ⊓ subfieldToIF h.hKE := ⟨hx, hx'⟩
  rw [h.hld.inf_eq_bot] at hm
  obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.mp hm
  exact z.2

theorem Valid.nonalg_height_outside (h : Valid 1 P) (hs : Start P e c)
    (hna : (P.graph 0).nonalgebraic) :
    φ (P.p 1 (e none)) ∉ (lineField ℂ φ c).toSubfield := by
  rw [lineField_complex_eq]
  intro he
  have ht := (individual_criterion (PhaseFrac n) (h.unit 0 (by decide))
    (h.incidence 0 Nat.one_pos) (h.transverse 0 Nat.one_pos)
    hs.first (incident_shift_coordinates h hs.chart) hs.jac).mpr
      ((h.nonalgebraic_at Nat.one_pos).mp hna)
  apply ht
  apply algebraic_of_mem
  exact imaginary_descent (fracToAlg n) (phaseI_sq n) (phase_real n) he

theorem Valid.free_head_iff (h : Valid (q+1) P) (hs : Start P e c)
    (ht : Start (P.suffix 1) a b) (hna : (P.graph 0).nonalgebraic) :
    HeadFree P q c b ↔
      φ (P.p 1 (a none)) ∉ (pathField ℂ φ b q (P.suffix 1)).toSubfield := by
  have hm := (path_contains (q := 1) (P := P) (ι := φ) (c := c) (K := ℂ)
    (fun r => ⟨(r : ℂ),phaseEmb_C n r⟩)).position 0 Nat.one_pos (a none)
  constructor
  · intro hf he
    have ha : φ (P.p 1 (a none)) ∈ (lineField ℂ φ b).toSubfield :=
      FreeOver.intersection hf hm he
    have hc := (h.prefix (by omega : 1 ≤ q+1)).back.nonalg_height_outside
      (show Start (P.back 1) a b from ⟨ht.first,ht.chart,ht.jac⟩) hna
    exact hc ha
  · intro ho
    rcases h.free_head_or_redundant hs ht hna with hfree|hr
    · exact hfree
    apply (ho ?_).elim
    rw [← hr]
    exact path_mono ℂ φ c (by omega : 1 ≤ q+1) hm

end Ivrii.Formal
