module
public import TwoTermWeylLawLean.R9Ivrii.RecoveringWindow

/-! # The three overlapping windows of a signed seven-reflection identity -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)


theorem Seven.trap (h : Seven P g) (hn : 1 ≤ n) (hB : HighMirror (P.graph 1))
    (hC : HighMirror (P.graph 2)) (hD : HighMirror (P.graph 3))
    (hE : HighMirror (P.graph 4)) : False := by
  let B := P.suffix 1
  let C := B.suffix 1
  let D := C.suffix 1
  let E := D.suffix 1
  have vb : Valid 4 B := h.valid.suffix (by decide : 1+4 ≤ 7)
  have vc : Valid 3 C := vb.suffix (by decide : 1+3 ≤ 4)
  have vd : Valid 2 D := vc.suffix (by decide : 1+2 ≤ 3)
  have ve : Valid 1 E := vd.suffix (by decide : 1+1 ≤ 2)
  obtain ⟨e,b,he,hb,hj⟩ := vb.full
  obtain ⟨a,c,ha,hc,hk⟩ := vc.full
  obtain ⟨f,d,hf,hd,hl⟩ := vd.full
  obtain ⟨k,t,hk',ht,hm⟩ := ve.full
  obtain ⟨l,u,hl',hu,ho⟩ := ve.full_at 1 le_rfl
  have sb : Start B e b := ⟨he,hb,hj⟩
  have sc : Start C a c := ⟨ha,hc,hk⟩
  have sd : Start D f d := ⟨hf,hd,hl⟩
  have se : Start E k t := ⟨hk',ht,hm⟩
  have sf : Start (E.suffix 1) l u := ⟨hl',hu,ho⟩
  obtain ⟨T,hout,hle,hdc,hcd⟩ := shared_link (vc.prefix (by decide : 2 ≤ 3)) sc sd hC hD
  have hleft : singleField B b ≤ T := by
    exact recovering_window hn (h.valid.prefix (by decide : 4 ≤ 7)) (h.prefix hn)
      (fun i hi => h.algebraic hn i (by omega)) sb sc sd hB hC hcd
  have hright : singleField E t ≤ T := by
    let R := (P.back 7).suffix 1
    have sr : Start (R.suffix 1) l u :=
      ⟨hl',incident_shift_coordinates (q := 5) (h.valid.prefix (by decide : 6 ≤ 7)) hu,ho⟩
    have st : Start ((R.suffix 1).suffix 1) k t :=
      ⟨hk',incident_shift_coordinates (q := 0) ve ht,hm⟩
    have su : Start (((R.suffix 1).suffix 1).suffix 1) f d :=
      ⟨hf,incident_shift_coordinates (q := 0) (vd.prefix (by decide : 1 ≤ 2)) hd,hl⟩
    rw [← singleField_flip (Q := R.suffix 1) ve se sf rfl rfl]
    apply recovering_window hn (h.reverse.valid.suffix (by decide : 1+4 ≤ 7))
      (h.reverse.second hn) (fun i hi => h.reverse.algebraic hn (1+i) (by omega))
      sr st su hE hD
    rw [singleField_flip (Q := (R.suffix 1).suffix 1) (vd.prefix (by decide : 1 ≤ 2))
      sd se rfl rfl,singleField_flip (Q := ((R.suffix 1).suffix 1).suffix 1)
      (vc.prefix (by decide : 1 ≤ 3)) sc sd rfl rfl,sup_comm]
    exact hdc
  have hx := (h.second hn).scale_at vb sb (by decide : 2 ≤ 4) f
  rw [four_fields vb sb sc sd se] at hx
  exact hout ((sup_le hleft (sup_le (sup_le_iff.mp hle).1
    (sup_le (sup_le_iff.mp hle).2 hright))) hx)

theorem formal_seven (hn : 1 ≤ n) (hv : Valid 7 P) (hi : IdentityOnLines 7 P g) :
    action 7 P g = 0 := by
  by_contra he
  obtain ⟨_,h,hb,hc,hd,he'⟩ := Seven.run ⟨hv,hi,he⟩ hn
  exact h.trap hn hb hc hd he'

theorem formal_upto_seven (hn : 1 ≤ n) (hq : q ≤ 7) (h : Valid q P)
    (hi : IdentityOnLines q P g) : action q P g = 0 := by
  rcases (show q ≤ 6 ∨ q = 7 by omega) with hq'|rfl
  · exact formal_upto_six hn hq' h hi
  · exact formal_seven hn h hi

end Ivrii.Formal
