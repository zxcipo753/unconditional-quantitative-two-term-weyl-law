module
public import TwoTermWeylLawLean.R9Ivrii.SharedAction

/-! # Passing the third contact over a free middle mark -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

open RegularWord
theorem free_middle_pass (hn : 1 ≤ n) (h : Valid 3 P) (hs : Start P e b)
    (ht : Start (P.suffix 1) a c) (hu : Start ((P.suffix 1).suffix 1) f d)
    (ha : ¬ PlaneOrNonalgebraic (P.graph 0) (P.p 1)) (hb : FreePos P 1)
    (hc : ¬ PlaneOrNonalgebraic (P.graph 2) (P.p 3))
    (hne : ¬ singleField P b ≤ singleField (P.suffix 1) c ⊔
      singleField ((P.suffix 1).suffix 1) d) :
    BothEnds b P 3 e (scale ι (P.u 0) e) := by
  have h1 := h.prefix (by decide : 1 ≤ 3)
  have h2 := h.prefix (by decide : 2 ≤ 3)
  have h12 := h.suffix (by decide : 1+2 ≤ 3)
  have h₁ := h12.prefix (by decide : 1 ≤ 2)
  have h₂ := h12.suffix (by decide : 1+1 ≤ 2)
  have hfree : FreeCut (PhaseFrac n) b P 1 := hs.first_free h2 (fun i hi => by
    obtain rfl : i = 0 := by omega
    exact fun he => ha (.inl he)) hb
  have H := (hs.arbitrary (PhaseFrac n) hn h1).step hn h2 hs (.inl hfree)
  have hk : P.u 2 (e none) ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hh⟩ := H
    exact fun he => hh.1 (by rw [Function.comp_apply,he,map_zero])
  have hf := (h.nonalgebraic_at (by decide : 1 < 3)).mpr hb
  obtain ⟨F,hz,hi,hm,hx,hg⟩ := h₂.contact_equation hc
  obtain ⟨ε,sC⟩ := h₂.symmetric_contact hu hz hi hm
  obtain ⟨G,hz',hi',hm',_⟩ := h1.contact_equation ha
  obtain ⟨δ,sA⟩ := h1.back.symmetric_contact
    (show Start (P.back 1) a c from ⟨ht.first,ht.chart,ht.jac⟩) hz' hi' hm'
  rw [← pathField_reverse_C n h1 hs.first hs.chart ht.first ht.chart] at sA
  have hl := regular_path h₁ ht (fun i hi => by
    obtain rfl : i = 0 := by omega
    exact hf)
  have hr := regular_path h₁.back
    (show Start ((P.suffix 1).back 1) f d from ⟨hu.first,hu.chart,hu.jac⟩) (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact hf)
  rw [← pathField_reverse_C n h₁ ht.first ht.chart hu.first hu.chart] at hr
  have s := sC.regular_base_change hr.1 hr.2
  have v := sA.regular_base_change hl.1 hl.2
  let A := singleField P b
  let B := singleField (P.suffix 1) c
  let C := singleField ((P.suffix 1).suffix 1) d
  have hne' : ¬ C ⊔ B ≤ A ⊔ B := by
    intro he
    rcases v.simple.disjoint_or_le s.hEH with he'|he'
    · exact s.simple.1.not_ge (fun y hy => he' y hy (he hy))
    exact hne (le_sup_left.trans (he'.trans (sup_comm C B).le))
  have hd : DegreeAtLeast (A ⊔ B) ((C ⊔ B) ⊔ (A ⊔ B)) (F.totalDegree-1) :=
    s.across_any v hne'
  have he : marked P b 2 = A ⊔ B := pathField_split_C n h2 (by decide : 1 ≤ 2)
    hs.first hs.chart ht.first ht.chart
  have he' : marked P b 3 = A ⊔ (B ⊔ C) := by
    rw [marked,pathField_split_C n h (by decide : 1 ≤ 3) hs.first hs.chart ht.first ht.chart]
    change A ⊔ (pathField ℂ φ c 2 (P.suffix 1)).toSubfield = _
    rw [pathField_split_C n h12 (by decide : 1 ≤ 2) ht.first ht.chart hu.first hu.chart]
    rfl
  apply H.step hn h hs
  by_cases h3 : 3 ≤ F.totalDegree
  · apply h.pass_degree (m := F.totalDegree-1) hs hk hx hg _ (by omega)
    rw [he,he']
    rw [sup_comm (C ⊔ B),sup_assoc A,sup_comm C B,sup_left_idem] at hd
    exact hd
  have hlight : LightMark (P.p 3) := .inr ⟨F,hx,hg,.inr (by omega)⟩
  refine (hlight.passable_or_equal h hs hk).resolve_right fun hh => hne' ?_
  have hm : marked P b 3 = marked P b 2 := by
    unfold marked
    rw [pathField_complex_eq,pathField_complex_eq]
    exact congrArg (complexifySubfield n) hh
  rw [he,he'] at hm
  exact (sup_comm C B).le.trans (le_sup_right.trans hm.le)

end Ivrii.Formal
