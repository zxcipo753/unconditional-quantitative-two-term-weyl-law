module
public import TwoTermWeylLawLean.R9Ivrii.SmallContact

/-! # Two terminal contacts on opposite sides of a common null arc -/

public section
noncomputable section
namespace Ivrii.Formal
open NullArc
namespace NullArc

variable {n q : ℕ} {P : Path n} {e a d : Axes n} {c b v : Vars n → R n}
  {L : Type} [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
  [Algebra ℝ L] [IsScalarTower ℝ (R n) L] {x : L}
local notation "ι" => algebraMap (R n) L

omit [CharZero L] in
theorem reverse_cut (h : Valid (q+1) P) (hs : Start (P.suffix 1) a b)
    (hr : Start (P.back (q+1)) d v) :
    cut L b (P.suffix 1) q = cut L v (P.back (q+1)) q :=
  congrArg IntermediateField.toSubfield
    (reverse_segment L h (Nat.add_comm 1 q) hs.first hs.chart hr.first hr.chart)

omit [CharZero L] in
theorem BothEnds.reverse_tail (H : BothEnds b (P.suffix 1) q e x) (h : Valid (q+1) P)
    (hs : Start (P.suffix 1) a b) (hr : Start (P.back (q+1)) d v) :
    BothEnds v (P.back (q+1)) q e x := by
  obtain ⟨K,T,hK,hT,hR,hA,hS,hF,f,hf,hx,hi,ha⟩ := H
  unfold BothEnds
  rw [← reverse_cut h hs hr]
  refine ⟨K,T,hK,hT,hR,hA,hS,hF,f,hf,hx,?_,?_⟩
  · simpa only [Path.suffix, Path.back, Nat.sub_zero, Nat.zero_sub, Nat.add_comm 1 q] using ha
  · cases q with
    | zero => exact hi
    | succ q =>
      have ht : ι ∘ P.p 2 = ι ∘ P.p 1 + ι (P.travel 1) • (ι ∘ P.u 1) := by
        rw [h.line 1 (by omega)]
        funext j
        simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
      change RayImage K f e (ι ∘ P.p 1) (ι ∘ P.u 1) at hi
      have hu := hi.shift (ι (P.travel 1))
      rw [← ht] at hu
      simp only [Path.back, Nat.succ_sub_one, show q+1+1-q = 2 by omega,
        show q+1+1-(q+1) = 1 by omega]
      exact hu

/-- When the new left contact is redundant the right ray is already
defined over the enlarged interval. Otherwise extend in reverse. -/
theorem BothEnds.prepend (H : BothEnds b (P.suffix 1) q e x) (hn : 1 ≤ n)
    (h : Valid (q+1) P) (hs : Start (P.suffix 1) a b) (h₀ : Start P d v)
    (hm : LightMark (P.p 1)) : AtCut v P (q+1) e x := by
  obtain ⟨k,u,hk,hl,hj⟩ := h.back.full
  have hr : Start (P.back (q+1)) k u := ⟨hk,hl,hj⟩
  have hb := H.reverse_tail h hs hr
  have he : cut L v P (q+1) = cut L u (P.back (q+1)) (q+1) :=
    congrArg IntermediateField.toSubfield
      (reversed_field L h h₀.first h₀.chart hr.first hr.chart).1
  have hu : (P.back (q+1)).u q (e none) ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ha⟩ := hb
    exact fun hz => ha.1 (by rw [Function.comp_apply,hz,map_zero])
  have hm' : LightMark ((P.back (q+1)).p (q+1)) := by simpa [Path.back]
  unfold AtCut
  rw [he]
  rcases hm'.passable_or_equal (L := L) h.back hr hu with hp|hp
  · obtain ⟨K,T,hK,hT,hR,hA,hS,hF,f,hf,hx,hi,_⟩ := hb.step hn h.back hr hp
    exact ⟨K,T,hK,hT,hR,hA,hS,hF,f,hf,hx,hi⟩
  · rw [hp]
    obtain ⟨K,T,hK,hT,hR,hA,hS,hF,f,hf,hx,hi,_⟩ := hb
    exact ⟨K,T,hK,hT,hR,hA,hS,hF,f,hf,hx,hi⟩

theorem Start.exclude_two_ends (h₀ : Start P d v) (hs : Start (P.suffix 1) a b)
    (hn : 1 ≤ n) (h : Valid (q+2) P) (hq : 1 ≤ q)
    (hm : LightMark (P.p 1)) (hm' : LightMark (P.p (q+2)))
    (hc : ∀ i, 1 ≤ i → i < q → Passable L b (P.suffix 1) i (a none)) :
    scale ι (P.u 0) d ∉ cut L v P (q+2) := by
  have H := hs.chain hn (h.suffix (by omega : 1+q ≤ q+2)) hq hc
  have ha := H.prepend hn (h.prefix (by omega)) hs h₀ hm
  intro hx
  exact ha.exclude_light hn h h₀ hm' (scale_at_earlier_cut L h₀ h (by omega : 1 ≤ q+2) hx a)

end NullArc

variable {n q : ℕ} {P : Path n} {g : Motion n}

theorem formal_two_ends (hn : 1 ≤ n) (h : Valid (q+3) P) (hi : IdentityOnLines (q+3) P g)
    (hq : 1 ≤ q) (hm : LightMark (P.p 1)) (hm' : LightMark (P.p (q+2)))
    (hc : ∀ i, 1 ≤ i → i < q → RegularMark (P.p (i+2))) :
    action (q+3) P g = 0 := by
  obtain ⟨e,c,he,hl,hj⟩ := h.full
  obtain ⟨a,b,ha,hb,hk⟩ := h.full_at 1 (by omega)
  have hs : Start P e c := ⟨he,hl,hj⟩
  have ht : Start (P.suffix 1) a b := ⟨ha,hb,hk⟩
  by_contra hne
  apply hs.exclude_two_ends ht hn (h.prefix (Nat.le_succ _)) hq hm hm' _
    (orientation_at_cut (PhaseFrac n) hn h hi hne hs)
  intro i h₁ h₂
  obtain ⟨F, hf, hz, hg⟩ := hc i h₁ h₂
  right
  have heq : (P.suffix 1).p (i+1) = P.p (i+2) := by
    exact congrArg P.p (show 1+(i+1) = i+2 by omega)
  exact ⟨F, heq.symm ▸ hz, heq.symm ▸ hg, .inl hf⟩

theorem formal_four_ends (hn : 1 ≤ n) (h : Valid 4 P) (hi : IdentityOnLines 4 P g)
    (h0 : LightMark (P.p 1)) (h2 : LightMark (P.p 3)) : action 4 P g = 0 :=
  formal_two_ends (q := 1) hn h hi le_rfl h0 h2 (by intros; omega)

theorem formal_four_odd_ends (hn : 1 ≤ n) (h : Valid 4 P) (hi : IdentityOnLines 4 P g)
    (h1 : LightMark (P.p 2)) (h3 : LightMark (P.p 4)) : action 4 P g = 0 := by
  have hz := formal_four_ends hn h.back (reverse_identity (q := 3) h hi) h3 h1
  rw [reverse_action hi] at hz
  exact neg_eq_zero.mp hz

end Ivrii.Formal
