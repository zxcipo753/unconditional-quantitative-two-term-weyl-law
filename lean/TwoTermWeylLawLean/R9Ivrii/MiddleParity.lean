module
public import TwoTermWeylLawLean.R9Ivrii.WindowDegree

/-! # A recovering interval cannot have exactly one low-degree middle contact -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

variable {u v w y : ℕ}

theorem Window.rear (h : Window P u v w y) (hn : 1 ≤ n)
    (hd : DifferentMarks (P.suffix 1)) (hw : w ≤ 3) : 4 ≤ y := by
  by_contra! hy
  obtain ⟨e,b,hs,hx⟩ := h.recovery
  have hp := fun i (hi : i < 2) => h.alg i (by omega)
  have hnp : ¬ IsHyperplaneStep P 2 := fun hh => h.alg 2 (by decide) (.inr hh)
  have H := hs.algebraic_pair hn (h.valid.prefix (by decide)) hp
    (four_grows hn h.valid hs hp hnp hx)
  apply H.last.exclude_two hn h.valid hs (h.third.light hw) (h.last.light (by omega)) _ hx
  apply third_grows_four h.valid hs hx h.alg hd
  rintro ⟨a,c,ht,hy'⟩
  exact three_nonplanar hn (h.valid.suffix (by decide : 1+3 ≤ 4)) ht hnp hy'

theorem Window.uneven (h : Window P u v w y) (hn : 1 ≤ n)
    (hb' : 4 ≤ v) (hc' : w ≤ 3) : False := by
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
  have middle : DifferentMarks (P.suffix 1) := by
    intro a' c' f' d' sp sq heq
    obtain ⟨_,⟨_,_,r,_⟩,_⟩ := h.unequal sp sq (by omega)
    exact r.simple.1.ne (by rw [heq,sup_idem])
  have hy := h.rear hn middle hc'
  obtain ⟨hw,hv',hT⟩ := h.unequal ht hu (by omega)
  by_cases hA : 4 ≤ u
  swap
  · exact h.light_front hn hs ht hu hv (by omega) hy (by omega) hv' hb'
  obtain ⟨m,hm',_,hL⟩ := h.left hn hs ht hu hv hA
  have hR := h.right hu hv (by omega)
  have hx := h.contains hs ht hu hv
  have hz := h.middle_square ht hu
  have hw2 := h.third.lower
  rcases (show w = 2 ∨ w = 3 by omega) with rfl|rfl
  · have hh := hR.envelope hv' (by omega) hz.2
    rw [sup_comm (singleField ((P.suffix 1).suffix 1) d)] at hh
    apply (hL.across_quad hm' (.inr hw)).avoid hh ((le_sup_left : singleField (P.suffix 1) c ≤
      singleField (P.suffix 1) c ⊔ singleField ((P.suffix 1).suffix 1) d) hz.1)
    rw [sup_assoc _,sup_left_comm _ (singleField (((P.suffix 1).suffix 1).suffix 1) t),sup_idem,
      sup_comm (singleField (((P.suffix 1).suffix 1).suffix 1) t),sup_assoc]
    exact hx
  obtain ⟨T,hN,ho,hle,hb''⟩ := hT
  apply hL.no_mix hm' hR (by omega) hv' hb' hw _ hz.1 hx
  refine ⟨T,hN,ho,hle,?_⟩
  rcases hb'' with heq|⟨N,r,δ,hv'',s,hN'⟩
  · exact .inl heq
  exact .inr ⟨N,r,δ,hb'.trans hv'',s,hN'⟩

theorem Window.middle (h : Window P u v w y) (hn : 1 ≤ n) : 4 ≤ v ↔ 4 ≤ w :=
  ⟨fun hv => Classical.byContradiction fun hw => h.uneven hn hv (by omega),
    fun hw => Classical.byContradiction fun hv => h.reverse.uneven hn hw (by omega)⟩

end Ivrii.Formal
