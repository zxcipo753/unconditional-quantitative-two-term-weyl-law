module
public import TwoTermWeylLawLean.R9Ivrii.QuadraticMiddle

/-! # Passing two full outer sheets, including coincident splitting fields -/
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

include h hn hs ht hu hv in
theorem Window.dual {N T : Subfield (PhaseAlg n)} {δ ε : PhaseAlg n}
    (s : SymSplit (B ⊔ C) (A ⊔ (B ⊔ C)) N u δ)
    (r : SymSplit (B ⊔ C) (D ⊔ (B ⊔ C)) T y ε)
    (hA : 4 ≤ u) (hD : 4 ≤ y) (hc : w ≤ 3)
    (hdif : DifferentMarks (P.suffix 1)) : False := by
  have hx := h.recovery.at_start h.valid hs
  have hnp : ¬ IsHyperplaneStep P 2 := fun hh => h.alg 2 (by decide) (.inr hh)
  have H := hs.algebraic_pair hn (h.valid.prefix (by decide)) (fun i hi => h.alg i (by omega))
    (four_grows hn h.valid hs (fun i hi => h.alg i (by omega)) hnp hx)
  have hg := third_grows_four h.valid hs hx h.alg hdif (by
    rintro ⟨i,j,sp,hh⟩
    exact three_nonplanar hn (h.valid.suffix (by decide : 1+3 ≤ 4)) sp hnp hh)
  have H' := (H.last.light hn (h.valid.prefix (by decide)) hs (h.third.light hc)).resolve_right hg
  have hk : P.u 3 (e none) ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ha⟩ := H'
    exact fun he => ha.1 (by rw [Function.comp_apply,he,map_zero])
  have hd := r.across s (by omega) hA (fun he =>
    (h.essential hn hs ht hu hv).2 (le_sup_left.trans he))
  have hd' : DegreeAtLeast (marked P b 3) (marked P b 4) (y-1) := by
    have hp := h.valid.prefix (by decide : 3 ≤ 4)
    rw [marked,marked,four_fields h.valid hs ht hu hv,
      pathField_split_C n hp (by decide : 1 ≤ 3) hs.first hs.chart ht.first ht.chart]
    change DegreeAtLeast (A ⊔ (pathField ℂ φ c 2 (P.suffix 1)).toSubfield) _ _
    rw [pathField_split_C n (hp.suffix (by decide : 1+2 ≤ 3)) (by decide : 1 ≤ 2)
      ht.first ht.chart hu.first hu.chart]
    rw [sup_comm (D ⊔ _),sup_assoc A,sup_left_comm _ D,sup_idem,sup_comm D,sup_assoc B] at hd
    exact hd
  obtain ⟨F,_,_,he,hz,hg'⟩ := h.last.equation
  exact (H'.step hn h.valid hs (h.valid.pass_degree hs hk hz hg' hd' (by omega))).exclude hx

include h hn in
theorem Window.quad_middle (hw : w = 2) (hv' : v ≤ 3) (ha' : 4 ≤ u) (hy : 4 ≤ y) : False := by
  subst w
  have h3 := h.valid.suffix (by decide : 1+3 ≤ 4)
  have h2 := h3.suffix (by decide : 1+2 ≤ 3)
  have h1 := h2.suffix (by decide : 1+1 ≤ 2)
  obtain ⟨e,b,he,hb,hj⟩ := h.valid.full
  obtain ⟨a,c,ha,hc,hk⟩ := h3.full
  obtain ⟨f,d,hf,hd,hl⟩ := h2.full
  obtain ⟨k,t,ht',ht'',hm⟩ := h1.full
  have hs : Start P e b := ⟨he,hb,hj⟩
  have ht : Start (P.suffix 1) a c := ⟨ha,hc,hk⟩
  have hu : Start ((P.suffix 1).suffix 1) f d := ⟨hf,hd,hl⟩
  have hv : Start (((P.suffix 1).suffix 1).suffix 1) k t := ⟨ht',ht'',hm⟩
  let X := singleField P b
  let Y := singleField (P.suffix 1) c
  let Z := singleField ((P.suffix 1).suffix 1) d
  let W := singleField (((P.suffix 1).suffix 1).suffix 1) t
  have h₁ := h3.prefix (by decide : 1 ≤ 3)
  have h₂ := h2.prefix (by decide : 1 ≤ 2)
  have hmid := h3.prefix (by decide : 2 ≤ 3)
  have hquad := (RankedMark.sheet (P := (P.suffix 1).suffix 1) h.third h₂ hu).quad
    (RankedMark.outgoing (P := P.suffix 1) h.second h₁ ht hu) h.second.lower
    (((independent_of_jacobian hu.jac).map' (phaseEmb_injective n)).extendScalars ℂ)
  obtain ⟨m,hmm,heq,hL⟩ := h.left hn hs ht hu hv ha'
  have he : m = u := heq (by omega)
  subst m
  have hR := h.right hu hv (by omega)
  have hst := hL.quadratic hmm hquad
  have hx := h.contains hs ht hu hv
  have hz := (h.middle_square ht hu).1
  have hsq := (le_sup_left : Y ≤ Y ⊔ Z) hz
  have hzx : scale φ (P.u 2) f ∈ X ⊔ (Y ⊔ Z) ⊔ (W ⊔ (Y ⊔ Z)) := by
    rw [sup_assoc X,sup_left_comm _ W,sup_idem,sup_comm W,sup_assoc Y]
    exact hx
  have hdif : DifferentMarks (P.suffix 1) := by
    intro a' c' f' d' sp sq he
    have same {Q : Path n} {l j : Axes n} {p r : Vars n → R n} (v' : Valid 1 Q)
        (sp' : Start Q l p) (sr : Start Q j r) : singleField Q p = singleField Q r := by
      obtain ⟨_,_,h0,hc',_⟩ := v'.full_at 1 le_rfl
      unfold singleField
      rw [pathField_reverse_C n v' sp'.first sp'.chart h0 hc',pathField_reverse_C n v' sr.first sr.chart h0 hc']
    have he' : Y = Z := (same h₁ ht sp).trans (he.trans (same h₂ sq hu))
    obtain ⟨N,δ,s,ho⟩ := hR
    apply hst.avoid _ hsq hzx
    change SafeNormal (Y ⊔ Z) (W ⊔ (Y ⊔ Z)) (scale φ (P.u 2) f)
    rw [he',sup_idem]
    exact ⟨_,s.normal,s.hHN,ho⟩
  have hbc := hmid.adjacent_simple ht hu (fun i hi => h.alg (1+i) (by omega))
  change Z = Y ⊔ Z ∨ SimpleExtension Z (Y ⊔ Z) at hbc
  rw [sup_comm Y Z] at hbc
  have hd' := hR.change hbc
  change (∃ N δ, SymSplit (Z ⊔ Y) (W ⊔ (Z ⊔ Y)) N y δ) ∨ SafeNormal (Z ⊔ Y) (W ⊔ (Z ⊔ Y)) (scale φ (P.u 2) f) at hd'
  rw [sup_comm Z Y] at hd'
  rcases hd' with ⟨T,ε,r⟩|hd'
  swap
  · exact hst.avoid hd' hsq hzx
  have hl' : Y = Y ⊔ Z ∨ SimpleExtension Y (Y ⊔ Z) := by
    rcases hquad with he|⟨_,_,s⟩
    · exact .inl he
    exact .inr s.simple
  rcases hL.change hl' with ⟨N,δ,s⟩|hl'
  · exact h.dual hn hs ht hu hv s r (by omega) hy (by decide) hdif
  apply (StableSquares.sheet r (by omega)).avoid hl' hsq
  rw [sup_comm]
  exact hzx

end Ivrii.Formal
