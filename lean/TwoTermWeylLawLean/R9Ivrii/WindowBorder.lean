module
public import TwoTermWeylLawLean.R9Ivrii.DoubleWing

/-! # A high outer contact cannot border a quadratic middle contact -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

variable {u v w y : ℕ}

theorem Window.no_quad (h : Window P u v w y) (hn : 1 ≤ n)
    (hA : 4 ≤ u) (hB : v = 2) : False := by
  have hw : w ≤ 3 := by
    have := h.middle hn
    omega
  by_cases hdif : DifferentMarks (P.suffix 1)
  · exact h.reverse.quad_middle hn hB hw (h.rear hn hdif hw) hA
  unfold DifferentMarks at hdif
  push Not at hdif
  obtain ⟨a,c,f,d,ht,hu,heq⟩ := hdif
  have h3 := h.valid.suffix (by decide : 1+3 ≤ 4)
  have h2 := h3.suffix (by decide : 1+2 ≤ 3)
  have h1 := h2.suffix (by decide : 1+1 ≤ 2)
  obtain ⟨e,b,he,hb,hj⟩ := h.valid.full
  obtain ⟨k,t,hk,hk',hm⟩ := h1.full
  have hs : Start P e b := ⟨he,hb,hj⟩
  have hv : Start (((P.suffix 1).suffix 1).suffix 1) k t := ⟨hk,hk',hm⟩
  obtain ⟨m,hm',_,N,δ,s,ho⟩ := h.left hn hs ht hu hv hA
  have hx := h.contains hs ht hu hv
  rw [heq,sup_left_idem] at hx
  have hcd : singleField ((P.suffix 1).suffix 1) d = singleField ((P.suffix 1).suffix 1) d ⊔
      singleField (((P.suffix 1).suffix 1).suffix 1) t ∨
      SimpleExtension (singleField ((P.suffix 1).suffix 1) d)
        (singleField ((P.suffix 1).suffix 1) d ⊔ singleField (((P.suffix 1).suffix 1).suffix 1) t) := by
    have h₂ := h2.prefix (by decide : 1 ≤ 2)
    have h₃ := h1
    obtain ⟨l,j,hh₁,hh₂,hh₃⟩ := h1.full_at 1 le_rfl
    have sp : Start ((((P.suffix 1).suffix 1).suffix 1).suffix 1) l j := ⟨hh₁,hh₂,hh₃⟩
    have sr : Start (((P.suffix 1).suffix 1).back 2) l j := ⟨hh₁,hh₂,hh₃⟩
    have st : Start ((((P.suffix 1).suffix 1).back 2).suffix 1) k t :=
      ⟨hk,incident_shift_coordinates (q := 0) h1 hk',hm⟩
    have h' := h2.back.adjacent_simple sr st (by
      intro i hi
      interval_cases i
      · exact h.alg 3 (by decide)
      · exact h.alg 2 (by decide))
    dsimp only at h'
    rw [singleField_flip (Q := ((P.suffix 1).suffix 1).back 2) h₃ hv sp rfl rfl,
      singleField_flip (Q := (((P.suffix 1).suffix 1).back 2).suffix 1) h₂ hu hv rfl rfl,
      sup_comm] at h'
    exact h'
  have hout := two_marks_nonsquare_C hn h2 hu
  rw [pathField_split_C n h2 (by decide : 1 ≤ 2) hu.first hu.chart hv.first hv.chart] at hout
  rw [heq] at s
  apply s.exclude_sup hm' hcd (h.middle_square ht hu).2 ho hout
  rw [sup_assoc,sup_left_idem]
  exact hx

theorem Window.front_diff (h : Window P u v w y) (hn : 1 ≤ n) : DifferentMarks P := by
  intro e b a c hs ht he
  obtain ⟨f,d,hf,hd,hl⟩ := h.valid.full_at 2 (by decide)
  obtain ⟨k,t,hk,ht',hm⟩ := h.valid.full_at 3 (by decide)
  have hu : Start ((P.suffix 1).suffix 1) f d := ⟨hf,hd,hl⟩
  have hv : Start (((P.suffix 1).suffix 1).suffix 1) k t := ⟨hk,ht',hm⟩
  exact (h.essential hn hs ht hu hv).1 (he.le.trans le_sup_left)

end Ivrii.Formal
