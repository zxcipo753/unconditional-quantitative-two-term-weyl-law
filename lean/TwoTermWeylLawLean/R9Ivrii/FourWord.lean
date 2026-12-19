module
public import TwoTermWeylLawLean.R9Ivrii.AdjacentSheets
public import TwoTermWeylLawLean.R9Ivrii.FourLight

/-! # The formal action through four reflections

At a putative nonzero four-step identity, every mirror has degree at least
four. Work over the middle marked contact of the first three. Adjoining
either neighbour gives a primitive sheet or adds nothing. The normal
closure on the left omits the direction, and the two-mark theorem
excludes it on the right. -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc

variable {M : Type} [Field M] [CharZero M] {K H L : Subfield M}

theorem SheetOver.exclude {z : M} (h : SheetOver K H z)
    (l : K = L ∨ SimpleExtension K L) (hz : z^2 ∈ K) (hl : z ∉ L) :
    z ∉ H ⊔ L := by
  rcases h with rfl | ⟨N,m,δ,hm,s,hn⟩
  · rwa [sup_eq_right.mpr (l.elim (fun he => he.le) (fun he => he.1.le))]
  · exact s.exclude_sup hm l hz hn hl

variable {n q : ℕ} {P : Path n} {g : Motion n} {e a : Axes n} {b c : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

def HighMirror (G : Graph n) : Prop :=
  ∃ F : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval G.plot F = 0 ∧
    Irreducible (complexifyPoly (Axis n) F) ∧ 4 ≤ F.totalDegree

theorem Valid.high_sheet (h : Valid 1 P) (hs : Start P e b) (hg : HighMirror (P.graph 0)) :
    HighSheet e (phaseEmb n ∘ b) (pathField ℂ φ b 1 P).toSubfield := by
  obtain ⟨F,hz,hir,hd⟩ := hg
  obtain ⟨i,w⟩ := h.section_tangent hs hz hir (by omega)
  have ha : ¬ (P.graph 0).nonalgebraic := fun hi =>
    hir.ne_zero (by rw [(algebraicIndependent_iff.mp hi) F hz,map_zero])
  exact ⟨F,_,i,w,hir,hd,(h.incidence 0 Nat.one_pos).section_root
    (fun j => (incident_shift_coordinates h hs.chart j).2) hz,h.one_sheet hs ha⟩

theorem Valid.high_outgoing (h : Valid 1 P) (hs : Start P e b)
    (ht : Start (P.suffix 1) a c) (hg : HighMirror (P.graph 0)) :
    HighSheet a (phaseEmb n ∘ c) (pathField ℂ φ b 1 P).toSubfield := by
  rw [pathField_reverse_C n h hs.first hs.chart ht.first ht.chart]
  exact h.back.high_sheet (show Start (P.back 1) a c from ⟨ht.first,ht.chart,ht.jac⟩) hg

def NonlinearMirror (G : Graph n) : Prop :=
  ∃ F : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval G.plot F = 0 ∧
    Irreducible (complexifyPoly (Axis n) F) ∧ 2 ≤ F.totalDegree

theorem Valid.algebraic_sheet (h : Valid 1 P) (hs : Start P e b) (hg : NonlinearMirror (P.graph 0)) :
    AlgebraicSheet e (phaseEmb n ∘ b) (pathField ℂ φ b 1 P).toSubfield := by
  obtain ⟨F,hz,hir,hd⟩ := hg
  obtain ⟨i,w⟩ := h.section_tangent hs hz hir (by omega)
  have ha : ¬ (P.graph 0).nonalgebraic := fun hi =>
    hir.ne_zero (by rw [(algebraicIndependent_iff.mp hi) F hz,map_zero])
  exact ⟨F,_,i,w,hir,hd,(h.incidence 0 Nat.one_pos).section_root
    (fun j => (incident_shift_coordinates h hs.chart j).2) hz,h.one_sheet hs ha⟩

theorem Valid.algebraic_outgoing (h : Valid 1 P) (hs : Start P e b)
    (ht : Start (P.suffix 1) a c) (hg : NonlinearMirror (P.graph 0)) :
    AlgebraicSheet a (phaseEmb n ∘ c) (pathField ℂ φ b 1 P).toSubfield := by
  rw [pathField_reverse_C n h hs.first hs.chart ht.first ht.chart]
  exact h.back.algebraic_sheet (show Start (P.back 1) a c from ⟨ht.first,ht.chart,ht.jac⟩) hg

theorem three_outer_exclude (hn : 1 ≤ n) (h : Valid 3 P) (hs : Start P e b)
    (ht : Start (P.suffix 1) a c) (hleft : HighMirror (P.graph 0))
    (hm : NonlinearMirror (P.graph 1)) (hr : HighMirror (P.graph 2)) :
    scale φ (P.u 1) a ∉ (pathField ℂ φ b 3 P).toSubfield := by
  let Q := P.suffix 1
  have hv : Valid 2 Q := h.suffix (by decide : 1+2 ≤ 3)
  have h₀ := h.prefix (by decide : 1 ≤ 3)
  have h₁ := hv.prefix (by decide : 1 ≤ 2)
  have h₂ := hv.suffix (by decide : 1+1 ≤ 2)
  obtain ⟨f,d,hf,hl,hj⟩ := hv.full_at 1 (by decide)
  have hu : Start (Q.suffix 1) f d := ⟨hf,hl,hj⟩
  have hc : AlgebraicIndependent ℂ (phaseEmb n ∘ c) :=
    ((independent_of_jacobian ht.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hd : AlgebraicIndependent ℂ (phaseEmb n ∘ d) :=
    ((independent_of_jacobian hu.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hz := scale_square («ι» := φ) (phaseEmb_injective n)
    ht.first (fun i => (ht.chart i).1) (hv.unit 0 (Nat.zero_le _))
  have hw := scale_square («ι» := φ) (phaseEmb_injective n)
    hu.first (fun i => (hu.chart i).1) (h₂.unit 0 (Nat.zero_le _))
  have left := (h₀.high_outgoing hs ht hleft).over_algebraic
    (h₁.algebraic_sheet ht hm) hc hz
  have right := ((h₂.high_sheet hu hr).over_algebraic
    (h₁.algebraic_outgoing ht hu hm) hd hw).primitive
  rw [sup_comm] at right
  have he := pathField_split_C n hv (by decide : 1 ≤ 2) ht.first ht.chart hu.first hu.chart
  have hm := two_marks_nonsquare_C hn hv ht
  rw [he] at hm
  have hsq := (scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
    ht.first (fun i => (ht.chart i).1)).square (hv.unit 0 (Nat.zero_le _))
  have hx := left.exclude right (line_le_path hsq) hm
  rw [pathField_split_C n h (by decide : 1 ≤ 3) hs.first hs.chart ht.first ht.chart]
  change scale φ (P.u 1) a ∉ _ ⊔ (pathField ℂ φ c 2 Q).toSubfield
  rw [he]
  rw [sup_assoc, sup_left_idem] at hx
  exact hx

theorem three_high_exclude (hn : 1 ≤ n) (h : Valid 3 P) (hs : Start P e b)
    (ht : Start (P.suffix 1) a c) (hg : ∀ i < 3, HighMirror (P.graph i)) :
    scale φ (P.u 1) a ∉ (pathField ℂ φ b 3 P).toSubfield := by
  obtain ⟨G,hz,hir,hd⟩ := hg 1 (by decide)
  exact three_outer_exclude hn h hs ht (hg 0 (by decide)) ⟨G,hz,hir,by omega⟩ (hg 2 (by decide))

theorem formal_four (hn : 1 ≤ n) (h : Valid 4 P) (hi : IdentityOnLines 4 P g) :
    action 4 P g = 0 := by
  by_contra hne
  obtain ⟨e,b,he,hb,hj⟩ := h.full
  obtain ⟨a,c,ha,hc,hk⟩ := h.full_at 1 (by decide)
  have hs : Start P e b := ⟨he,hb,hj⟩
  have ht : Start (P.suffix 1) a c := ⟨ha,hc,hk⟩
  apply three_high_exclude hn (h.prefix (by decide)) hs ht _
    (orientation_at_cut_C (q := 3) hn h hi hne hs (by decide : 1 ≤ 3) a)
  intro i hi'
  obtain ⟨G,hz,hir,hd,_⟩ := four_circular hn h hi hne i (by omega)
  exact ⟨G,hz,hir,hd⟩

theorem formal_upto_four (hn : 1 ≤ n) (hq : q ≤ 4) (h : Valid q P)
    (hi : IdentityOnLines q P g) : action q P g = 0 := by
  rcases (show q ≤ 3 ∨ q = 4 by omega) with hq'|rfl
  · exact formal_upto_three hn hq' h hi
  · exact formal_four hn h hi

end Ivrii.Formal
