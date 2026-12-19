module
public import TwoTermWeylLawLean.R9Ivrii.WindowBorder

/-! # Two adjacent recovering intervals force quadratic exterior contacts -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

variable {u v w y l : ℕ}

theorem Window.high_core (h : Window P u v w y) (hn : 1 ≤ n)
    (j : Window (P.suffix 1) v w y l) : 4 ≤ v ∧ 4 ≤ w ∧ 4 ≤ y := by
  have hw : 4 ≤ w := by
    by_contra! hl
    exact (by omega : ¬ 4 ≤ w) ((j.middle hn).mpr
      (h.rear hn (j.front_diff hn) (by omega)))
  exact ⟨(h.middle hn).mpr hw,hw,(j.middle hn).mp hw⟩

theorem Window.quad_end (h : Window P u v w y) (hn : 1 ≤ n)
    (j : Window (P.suffix 1) v w y l) : l = 2 := by
  obtain ⟨hB,hC,hD⟩ := h.high_core hn j
  have hl := j.last.lower
  by_contra hne
  let Q := P.suffix 1
  have vb := j.valid
  have vc := vb.suffix (by decide : 1+3 ≤ 4)
  have vd := vc.suffix (by decide : 1+2 ≤ 3)
  have ve := vd.suffix (by decide : 1+1 ≤ 2)
  obtain ⟨e,b,he,hb,hj⟩ := vb.full
  obtain ⟨a,c,ha,hc,hk⟩ := vc.full
  obtain ⟨f,d,hf,hd,hj'⟩ := vd.full
  obtain ⟨k,t,hk',ht,hm⟩ := ve.full
  have sb : Start Q e b := ⟨he,hb,hj⟩
  have sc : Start (Q.suffix 1) a c := ⟨ha,hc,hk⟩
  have sd : Start ((Q.suffix 1).suffix 1) f d := ⟨hf,hd,hj'⟩
  have se : Start (((Q.suffix 1).suffix 1).suffix 1) k t := ⟨hk',ht,hm⟩
  have hc' : SizedSheet 4 f (phaseEmb n ∘ d) (singleField (Q.suffix 1) c) :=
    (vc.prefix (by decide : 1 ≤ 3)).high_outgoing sc sd (j.second.high hC)
  have hv := vd.prefix (by decide : 1 ≤ 2)
  have hd' := hv.high_sheet sd (j.third.high hD)
  have hi := ((independent_of_jacobian sd.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hz := scale_square («ι» := φ) (phaseEmb_injective n) sd.first (fun i => (sd.chart i).1)
    (hv.unit 0 (Nat.zero_le _))
  obtain ⟨T,hout,hle,_,hn',_,hcd⟩ := hc'.joint hd' (by decide) hi hz
  have hleft : singleField Q b ≤ T := recovering_window hn h.valid h.recovery h.alg
    sb sc sd (h.second.high hB) (h.third.high hC) hcd
  have he' : StableSquares (singleField ((Q.suffix 1).suffix 1) d)
      (singleField (((Q.suffix 1).suffix 1).suffix 1) t ⊔ singleField ((Q.suffix 1).suffix 1) d) := by
    by_cases hl' : l < y
    · have hs := RankedMark.sheet (P := ((Q.suffix 1).suffix 1).suffix 1) j.last ve se
      have hr := RankedMark.outgoing (P := (Q.suffix 1).suffix 1) j.third hv sd se
      have hv' := ((independent_of_jacobian se.jac).map' (phaseEmb_injective n)).extendScalars ℂ
      have hz' := scale_square («ι» := φ) (phaseEmb_injective n) se.first (fun i => (se.chart i).1)
        (ve.unit 0 (Nat.zero_le _))
      obtain ⟨_,_,_,_,_,⟨_,_,s,_⟩,_⟩ := hs.unequal hr hl hl' hv' hz'
      exact .sheet s (by omega)
    have hr := (high_link vd sd se (j.third.high hD) (j.last.high (by omega))).2.1
    rw [sup_comm]
    rcases hr with heq|⟨_,_,_,hm',s,_⟩
    · rw [← heq]; exact .refl _
    exact .sheet s hm'
  apply hout
  apply he'.2 T hn' _ (j.middle_square sc sd).2
  have hx := j.contains sb sc sd se
  exact (sup_le (hleft.trans le_sup_right)
    (sup_le ((sup_le_iff.mp hle).1.trans le_sup_right)
      (sup_le ((sup_le_iff.mp hle).2.trans le_sup_right) (le_sup_left.trans le_sup_left)))) hx

end Ivrii.Formal
