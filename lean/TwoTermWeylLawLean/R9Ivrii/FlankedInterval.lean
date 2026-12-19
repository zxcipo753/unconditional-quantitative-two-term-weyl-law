module
public import TwoTermWeylLawLean.R9Ivrii.SplitIntervals

/-! # Two light ends around a freely chosen interior contact -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)


variable {r s : ℕ}

theorem NullArc.BothEnds.turn (h : Valid (q+1) P) (hs : Start P e b)
    (ht : Start (P.back (q+1)) a c)
    (H : BothEnds c (P.back (q+1)) (q+1) a (scale ι (P.u (q+1)) a)) :
    BothEnds b P (q+1) a (scale ι (P.u (q+1)) a) := by
  have he : cut (PhaseFrac n) b P (q+1) = cut (PhaseFrac n) c (P.back (q+1)) (q+1) :=
    congrArg IntermediateField.toSubfield
      (reversed_field (PhaseFrac n) h hs.first hs.chart ht.first ht.chart).1
  obtain ⟨K,T,hK,hT,hR,hA,hS,hF,f,hf,hx,hi,ha⟩ := H
  unfold BothEnds
  rw [he]
  refine ⟨K,T,hK,hT,hR,hA,hS,hF,f,hf,hx,?_,hi⟩
  rw [show (P.back (q+1)).p (q+1) = P.p 1 by simp [Path.back],
    show (P.back (q+1)).u (q+1) = P.u 0 by simp [Path.back]] at ha
  have hp : ι ∘ P.p 1 + (-ι (P.travel 0)) • (ι ∘ P.u 0) = ι ∘ P.p 0 := by
    rw [h.line 0 (by omega)]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,map_add,map_mul]
    ring
  have hh := ha.shift (-ι (P.travel 0))
  rwa [hp] at hh

theorem both_pivot (hn : 1 ≤ n) (h : Valid q P) (hs : Start P e b) (hr : r < q)
    (ht : Start (P.back (r+1)) a c)
    (hp : ∀ i < q, i ≠ r → RegularMark (P.p (i+1))) :
    BothEnds b P q a (scale ι (P.u (r+1)) a) := by
  induction q,hr using Nat.le_induction with
  | base =>
    apply BothEnds.turn h hs ht
    apply ht.chain hn h.back (by omega)
    intro i hi hj
    obtain ⟨F,hf,hz,hg⟩ := hp (r+1-(i+1)) (by omega) (by omega)
    right
    unfold Admissible
    rw [P.back_contact hj]
    exact ⟨F,hz,hg,.inl hf⟩
  | succ q hr ih =>
    apply (ih (h.prefix (Nat.le_succ _)) (fun i hi => hp i (by omega))).step hn h hs
    obtain ⟨F,hf,hz,hg⟩ := hp q (by omega) (by omega)
    exact .inr ⟨F,hz,hg,.inl hf⟩

def Flanked (P : Path n) (q : ℕ) : Prop :=
  LightMark (P.p 1) ∧ LightMark (P.p (q+2)) ∧
    ∃ r < q, ∀ i < q, i ≠ r → RegularMark (P.p (i+2))

theorem Flanked.exclude (hf : Flanked P q) (hn : 1 ≤ n) (h : Valid (q+2) P) :
    ¬ Recovers P (q+2) := by
  rintro ⟨e,b,hs,hx⟩
  obtain ⟨hl,hr,r,hle,hreg⟩ := hf
  have hv := h.suffix (by omega : 1+q ≤ q+2)
  obtain ⟨a,c,ha,hc,hj⟩ := hv.full
  have ht : Start (P.suffix 1) a c := ⟨ha,hc,hj⟩
  obtain ⟨f,d,hd,hh,hk⟩ := hv.full_at (r+1) hle
  have hu : Start ((P.suffix 1).back (r+1)) f d := ⟨hd,hh,hk⟩
  have H := both_pivot hn hv ht hle hu (fun i hi hne => by
    simpa only [Path.suffix,show 1+(i+1) = i+2 by omega] using hreg i hi hne)
  have H' := H.prepend hn (h.prefix (Nat.le_succ _)) ht hs hl
  apply H'.exclude_light hn h hs hr
  exact scale_at_earlier_cut (PhaseFrac n) hs h (by omega : 1+(r+1) ≤ q+2) hx f

theorem formal_flanked (hn : 1 ≤ n) (h : Valid ((r+2)+(s+2)) P)
    (hi : IdentityOnLines ((r+2)+(s+2)) P g)
    (ha : ∀ i < s+2, ¬ FreePos (P.suffix (r+2)) i)
    (hl : Flanked P r) (hr : Flanked (P.suffix (r+2)) s) :
    action ((r+2)+(s+2)) P g = 0 := by
  by_contra he
  have hv := h.prefix (by omega : r+2 ≤ (r+2)+(s+2))
  exact (split_recovery h hi he ha).elim (fun hh => hl.exclude hn hv (hh.front hv))
    (hr.exclude hn (h.suffix (le_refl _)))

end Ivrii.Formal
