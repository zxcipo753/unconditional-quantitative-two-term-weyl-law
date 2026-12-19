module
public import TwoTermWeylLawLean.R9Ivrii.FreeQuadratic

/-! # The obstruction to recovering direction across one free contact -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

open RegularWord
theorem free_third_exclude (hn : 1 ≤ n) (h : Valid 4 P) (hx : Recovers P 4)
    (hp : ∀ i < 2, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (hnp : ¬ IsHyperplaneStep P 2) (hf' : FreePos P 2)
    (hD : ¬ PlaneOrNonalgebraic (P.graph 3) (P.p 4)) : False := by
  obtain ⟨e,b,hb,hb',hj₀⟩ := h.full
  have hs : Start P e b := ⟨hb,hb',hj₀⟩
  have h3 := h.suffix (by decide : 1+3 ≤ 4)
  have h23 := h3.suffix (by decide : 1+2 ≤ 3)
  have h₁ := h3.prefix (by decide : 1 ≤ 3)
  have h₂ := h23.prefix (by decide : 1 ≤ 2)
  have h₃ := h23.suffix (by decide : 1+1 ≤ 2)
  obtain ⟨a,c,ha,hc,hj⟩ := h3.full
  obtain ⟨f,d,hf,hd,hk⟩ := h23.full
  obtain ⟨k,t,ht,hl,hj'⟩ := h₃.full
  have hs1 : Start (P.suffix 1) a c := ⟨ha,hc,hj⟩
  have hs2 : Start ((P.suffix 1).suffix 1) f d := ⟨hf,hd,hk⟩
  have hs3 : Start (((P.suffix 1).suffix 1).suffix 1) k t := ⟨ht,hl,hj'⟩
  have hC := (h.nonalgebraic_at (by decide : 2 < 4)).mpr hf'
  have hm := hx.at_start h hs
  obtain ⟨F,hz,hir,hy,hpos,hgrad⟩ := h₃.contact_equation hD
  have hy' : 4 ≤ F.totalDegree := by
    by_contra! he
    exact free_four_forces hn h hs hp hnp hf' hm
      (LowDegree.light ⟨F,fun hh => hir.ne_zero (by rw [hh,map_zero]),hpos,by omega⟩)
  obtain ⟨ε,sD⟩ := h₃.symmetric_contact hs3 hz hir hy
  obtain ⟨G,hg,hgi,hdeg,_⟩ := h₁.contact_equation (hp 1 (by decide))
  obtain ⟨δ,sB⟩ := h₁.back.symmetric_contact
    (show Start ((P.suffix 1).back 1) f d from ⟨hf,hd,hk⟩) hg hgi hdeg
  rw [← pathField_reverse_C n h₁ ha hc hf hd] at sB
  have hr := regular_path h₂ hs2 (fun i hi => by
    obtain rfl : i = 0 := by omega
    exact hC)
  have hr' := regular_path h₂.back
    (show Start (((P.suffix 1).suffix 1).back 1) k t from ⟨ht,hl,hj'⟩) (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact hC)
  rw [← pathField_reverse_C n h₂ hf hd ht hl] at hr'
  let A := singleField P b
  let B := singleField (P.suffix 1) c
  let C := singleField ((P.suffix 1).suffix 1) d
  let D := singleField (((P.suffix 1).suffix 1).suffix 1) t
  rcases (h.prefix (by decide : 1 ≤ 4)).high_or_light (hp 0 (by decide)) with hA|hlow
  · by_cases hh : 3 ≤ G.totalDegree
    · exact long_bridge_exclude (q := 1) h hs hA ⟨G,hg,hgi,hh⟩
        (fun i hi => by
          obtain rfl : i = 0 := by omega
          exact hC) hD hm
    rw [show G.totalDegree = 2 by omega] at sB
    have hab := ((h.prefix (by decide : 1 ≤ 4)).high_outgoing hs hs1 hA).over_algebraic
      (h₁.algebraic_sheet hs1 ⟨G,hg,hgi,hdeg⟩)
      (((independent_of_jacobian hs1.jac).map' (phaseEmb_injective n)).extendScalars ℂ)
      (scale_square («ι» := φ) (phaseEmb_injective n) hs1.first (fun i => (hs1.chart i).1)
        (h₁.unit 0 (Nat.zero_le _)))
    have hne : ¬ A ≤ B := by
      intro he
      have hh := drop_recovered_head (q := 3) h hs hs1 hm
        (he.trans (path_mono _ _ _ (by decide : 1 ≤ 3)))
      exact three_nonplanar hn h3 hs1 hnp (hh.at_start h3 hs1)
    have hw : scale φ (P.u 1) a ^ 2 ∈ B := line_le_path
      ((scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
        hs1.first (fun i => (hs1.chart i).1)).square (h₁.unit 0 (Nat.zero_le _)))
    apply quad_bridge hab hw hne sB sD (by omega) hr hr'
    have hy₁ := hx.scale_at h hs (by decide : 1 ≤ 4) a
    rwa [four_fields h hs hs1 hs2 hs3] at hy₁
  have hne : ¬ D ≤ A ⊔ (B ⊔ C) := by
    have hnot := hp 1 (by decide)
    intro he
    have hh := hx.scale_at h hs (by decide : 0 ≤ 4) e
    rw [four_fields h hs hs1 hs2 hs3,← sup_assoc (singleField (P.suffix 1) c),← sup_assoc,sup_eq_left.mpr he] at hh
    have hp := h.prefix (by decide : 3 ≤ 4)
    have hx : scale φ (P.u 0) e ∈ marked P b 3 := by
      rw [marked,pathField_split_C n hp (by decide : 1 ≤ 3) hs.first hs.chart hs1.first hs1.chart]
      change _ ∈ _ ⊔ (pathField ℂ φ c 2 (P.suffix 1)).toSubfield
      rw [pathField_split_C n (h3.prefix (by decide : 2 ≤ 3)) (by decide : 1 ≤ 2)
        hs1.first hs1.chart hs2.first hs2.chart]
      exact hh
    rw [marked,pathField_complex_eq] at hx
    apply three_nonplanar hn hp hs (fun hh => hnot (.inr hh))
    apply imaginary_descent (fracToAlg n) (phaseI_sq n) (phase_real n)
    rw [scale,map_inv₀]
    exact hx
  have s := sD.regular_base_change hr'.1 hr'.2
  have t' := sB.regular_base_change hr.1 hr.2
  have hdg : DegreeAtLeast (B ⊔ C) ((D ⊔ C) ⊔ (B ⊔ C)) (F.totalDegree-1) :=
    s.across_any t' (fun he => hne ((le_sup_left.trans he).trans le_sup_right))
  have hd' : DegreeAtLeast (marked (P.suffix 1) c 2) (marked (P.suffix 1) c 3)
      (F.totalDegree-1) := by
    rw [marked,marked,pathField_split_C n (h3.prefix (by decide : 2 ≤ 3)) (by decide : 1 ≤ 2)
      hs1.first hs1.chart hs2.first hs2.chart,
      pathField_split_C n h3 (by decide : 1 ≤ 3) hs1.first hs1.chart hs2.first hs2.chart]
    change DegreeAtLeast (B ⊔ C) (B ⊔ (pathField ℂ φ d 2 ((P.suffix 1).suffix 1)).toSubfield) _
    rw [pathField_split_C n h23 (by decide : 1 ≤ 2) hs2.first hs2.chart hs3.first hs3.chart]
    rw [sup_assoc D C,sup_comm B C,sup_left_idem,sup_comm D,sup_comm C B,sup_assoc B] at hdg
    exact hdg
  have hpair := h3.prefix (by decide : 2 ≤ 3)
  have hfree : FreeCut (PhaseFrac n) c (P.suffix 1) 1 := hs1.first_free hpair
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact fun he => hp 1 (by decide) (.inl he)) hf'
  have H := (hs1.arbitrary (PhaseFrac n) hn h₁).step hn hpair hs1 (.inl hfree)
  have hk' : (P.suffix 1).u 2 (a none) ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hha⟩ := H
    exact fun he => hha.1 (by rw [Function.comp_apply,he,map_zero])
  have H' := H.step hn h3 hs1 (h3.pass_degree hs1 hk' hpos hgrad hd' (by omega))
  exact (H'.prepend hn h hs1 hs hlow).exclude
    (scale_at_earlier_cut (PhaseFrac n) hs h (by decide : 1 ≤ 4) hm a)

end Ivrii.Formal
