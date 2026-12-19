module
public import TwoTermWeylLawLean.R9Ivrii.FiveWindow

/-! # The signed five-reflection theorem

With the exceptional mirror last, the middle pair has a common
splitting field omitting the direction. The two windows starting at
the exceptional mirror put both outer marks in this same field. -/

public section
noncomputable section
namespace Ivrii.Formal
open NullArc

variable {n q : ℕ} {P Q : Path n} {g : Motion n} {e a f k : Axes n}
    {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

theorem singleField_congr (hp : P.p 1 = Q.p 1) (hg : P.graph 0 = Q.graph 0) :
    singleField P b = singleField Q b := by
  unfold singleField
  rw [path_succ,path_succ,path_zero,path_zero,hp,hg]

theorem singleField_flip (h : Valid 1 P) (hs : Start P e b) (ht : Start (P.suffix 1) a c)
    (hp : Q.p 1 = P.p 1) (hg : Q.graph 0 = P.graph 0) :
    singleField Q c = singleField P b := by
  change _ = (pathField ℂ φ b 1 P).toSubfield
  rw [pathField_reverse_C n h hs.first hs.chart ht.first ht.chart]
  exact singleField_congr hp hg

theorem Start.same_hit (h : Valid 1 P) (h' : Valid 1 Q) (hs : Start P e b)
    (hp : Q.p 1 = P.p 1) (hu : Q.u 0 = P.u 0) : Start Q e b := by
  refine ⟨by rw [hu]; exact hs.first,?_,hs.jac⟩
  intro i
  obtain ⟨hi,hj⟩ := incident_shift_coordinates (q := 0) h hs.chart i
  rw [hu]
  refine ⟨hi,?_⟩
  rw [← hp,h'.line 0 (by decide)] at hj
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hu,hi] at hj
  linear_combination hj

theorem five_trap (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (hne : action 5 P g ≠ 0) (hg : ∀ i < 4, HighMirror (P.graph i))
    (hs : Start P e b) (ht : Start (P.suffix 1) a c)
    (hu : Start ((P.suffix 1).suffix 1) f d)
    (hv : Start (((P.suffix 1).suffix 1).suffix 1) k t) : False := by
  have hB := h.suffix (by decide : 1+2 ≤ 5)
  have hC := hB.suffix (by decide : 1+1 ≤ 2)
  have hD := ((h.suffix (by decide : 1+3 ≤ 5)).suffix (by decide : 1+2 ≤ 3)).suffix
    (by decide : 1+1 ≤ 2)
  obtain ⟨T,ho,hbc,hcb,hbc'⟩ := shared_link hB ht hu (hg 1 (by decide)) (hg 2 (by decide))
  have hr := reverse_identity (q := 4) h hi
  have hn' : action 5 (P.back 5) g.inverse ≠ 0 := by
    rw [reverse_action hi]; exact neg_ne_zero.mpr hne
  have hright : singleField (((P.suffix 1).suffix 1).suffix 1) t ≤ T := by
    obtain ⟨l,u,hf,hl,hj⟩ := h.full_at 4 (by decide)
    have hu' : Start ((((P.suffix 1).suffix 1).suffix 1).suffix 1) l u := ⟨hf,hl,hj⟩
    let R := P.back 5
    have hd : Start (R.suffix 1) l u :=
      ⟨hf,incident_shift_coordinates (q := 4) h hl,hj⟩
    have hc : Start ((R.suffix 1).suffix 1) k t :=
      ⟨hv.first,incident_shift_coordinates (q := 0) hD hv.chart,hv.jac⟩
    have hb : Start (((R.suffix 1).suffix 1).suffix 1) f d :=
      ⟨hu.first,incident_shift_coordinates (q := 0) hC hu.chart,hu.jac⟩
    rw [← singleField_flip (Q := R.suffix 1) hD hv hu' rfl rfl]
    refine five_window hn h.back hr hn' hd hc hb (hg 3 (by decide)) (hg 2 (by decide)) ?_
    rw [singleField_flip (Q := (R.suffix 1).suffix 1) hC hu hv rfl rfl,
      singleField_flip (Q := ((R.suffix 1).suffix 1).suffix 1)
        (hB.prefix (by decide : 1 ≤ 2)) ht hu rfl rfl,sup_comm]
    exact hcb
  have hleft : singleField P b ≤ T := by
    obtain ⟨s,hp⟩ := hr.2
    let U := (P.back 5).cycle 4 g.inverse s
    have hU : Valid 5 U := h.back.cycle hr.1 hp
    have hiU : IdentityOnLines 5 U g.inverse := cycle_identity _ _ _ _
    have hnU : action 5 U g.inverse ≠ 0 := by
      rw [show action 5 U g.inverse = _ from cycle_action (q := 4) h.back hr.1 hp]
      exact hn'
    let W := U.back 5
    have hnW : action 5 W g.inverse.inverse ≠ 0 := by
      rw [show action 5 W g.inverse.inverse = _ from reverse_action hiU]
      exact neg_ne_zero.mpr hnU
    have ha : Start (W.suffix 1) e b :=
      Start.same_hit (h.prefix (by decide)) (hU.back.suffix (by decide : 1+1 ≤ 5)) hs rfl rfl
    have hb : Start ((W.suffix 1).suffix 1) a c := ⟨ht.first,ht.chart,ht.jac⟩
    have hc : Start (((W.suffix 1).suffix 1).suffix 1) f d := ⟨hu.first,hu.chart,hu.jac⟩
    rw [← singleField_congr (P := W.suffix 1) (Q := P) rfl rfl]
    refine five_window hn hU.back (reverse_identity (q := 4) hU hiU) hnW ha hb hc
      (hg 0 (by decide)) (hg 1 (by decide)) ?_
    rw [singleField_congr (P := (W.suffix 1).suffix 1) (Q := P.suffix 1) rfl rfl,
      singleField_congr (P := ((W.suffix 1).suffix 1).suffix 1)
        (Q := (P.suffix 1).suffix 1) rfl rfl]
    exact hbc'
  have hx := orientation_at_cut_C (q := 4) hn h hi hne hs (by decide : 2 ≤ 4) f
  rw [four_fields (h.prefix (by decide)) hs ht hu hv] at hx
  exact ho ((sup_le hleft (sup_le (sup_le_iff.mp hbc).1
    (sup_le (sup_le_iff.mp hbc).2 hright))) hx)

theorem formal_five (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g) :
    action 5 P g = 0 := by
  by_contra hne
  obtain ⟨Q,hQ,hg,he,hh⟩ := five_high_prefix hn h hi hne
  obtain ⟨e,b,he₀,hb,hj⟩ := hQ.full
  obtain ⟨a,c,ha,hc,hk⟩ := hQ.full_at 1 (by decide)
  obtain ⟨f,d,hf,hd,hl⟩ := hQ.full_at 2 (by decide)
  obtain ⟨k,t,hk',ht,hm⟩ := hQ.full_at 3 (by decide)
  exact five_trap (e := e) (a := a) (f := f) (k := k) (b := b) (c := c) (d := d) (t := t)
    hn hQ hg (fun hz => hne (he.symm.trans hz)) hh
    ⟨he₀,hb,hj⟩ ⟨ha,hc,hk⟩ ⟨hf,hd,hl⟩ ⟨hk',ht,hm⟩

theorem formal_upto_five (hn : 1 ≤ n) (hq : q ≤ 5) (h : Valid q P)
    (hi : IdentityOnLines q P g) : action q P g = 0 := by
  rcases (show q ≤ 4 ∨ q = 5 by omega) with hq'|rfl
  · exact formal_upto_four hn hq' h hi
  · exact formal_five hn h hi

end Ivrii.Formal
