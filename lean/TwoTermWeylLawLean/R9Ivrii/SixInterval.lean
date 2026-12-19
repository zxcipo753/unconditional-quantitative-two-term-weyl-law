module
public import TwoTermWeylLawLean.R9Ivrii.DistinctMarks

/-! # Recovering suffixes and strict growth at the head of a six-step interval -/
public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

theorem Six.five_suffix (h : Six P g) (hn : 1 ≤ n) : Recovers (P.suffix 1) 5 := by
  obtain ⟨s,hv⟩ := h.next
  obtain ⟨e,b,he,hb,hj⟩ := hv.valid.full
  have hs : Start (P.cycle 5 g s) e b := ⟨he,hb,hj⟩
  have hx := orientation_at_cut (q := 5) (PhaseFrac n) hn hv.valid hv.closes hv.nonzero hs
  have heq : marks (P.cycle 5 g s) 5 = marks (P.suffix 1) 5 := by
    ext x
    unfold marks
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    simp only [Path.cycle,Path.suffix,show i+1 ≤ 5 by omega,hi,ite_true,
      Nat.add_comm 1 i,Nat.add_comm 1 (i+1)]
  refine ⟨e,b,⟨he,hb,hj⟩,?_⟩
  unfold cut pathField at *
  rw [heq] at hx
  exact hx

theorem DifferentMarks.strict (hd : DifferentMarks P) (h : Valid 2 P)
    (hs : Start P e b) (ht : Start (P.suffix 1) a c)
    (ha : ∀ i < 2, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    singleField P b < singleField P b ⊔ singleField (P.suffix 1) c := by
  have h₀ := (h.prefix (by decide : 1 ≤ 2)).simple_outgoing hs ht
    (fun hh => ha 0 (by decide) (.inl ((h.nonalgebraic_at (by decide : 0 < 2)).mp hh)))
    (fun hh => ha 0 (by decide) (.inr hh))
  have h₁ := (h.suffix (by decide : 1+1 ≤ 2)).simple_contact ht
    (fun hh => ha 1 (by decide) (.inl ((h.nonalgebraic_at (by decide : 1 < 2)).mp hh)))
    (fun hh => ha 1 (by decide) (.inr hh))
  exact lt_of_le_not_ge le_sup_left fun he =>
    hd _ _ _ _ hs ht (h₀.eq_of_le h₁.1 (le_sup_right.trans he))

theorem drop_recovered_head (h : Valid (q+1) P) (hs : Start P e b)
    (ht : Start (P.suffix 1) a c) (hx : scale ι (P.u 0) e ∈ cut (PhaseFrac n) b P (q+1))
    (hle : singleField P b ≤ (pathField ℂ φ c q (P.suffix 1)).toSubfield) :
    Recovers (P.suffix 1) q := by
  unfold singleField at hle
  refine ⟨a,c,ht,?_⟩
  have hy := imaginaryBase_mem (fracToAlg n) (phaseI n)
    (scale_at_earlier_cut (PhaseFrac n) hs h (by omega : 1 ≤ q+1) hx a)
  rw [scale,map_inv₀] at hy
  change scale φ (P.u 1) a ∈ complexifySubfield n (pathField ℝ ι b (q+1) P).toSubfield at hy
  rw [← pathField_complex_eq,pathField_split_C n h (by omega : 1 ≤ q+1)
    hs.first hs.chart ht.first ht.chart,Nat.add_sub_cancel,sup_eq_right.mpr hle,
    pathField_complex_eq] at hy
  apply imaginary_descent (fracToAlg n) (phaseI_sq n) (phase_real n)
  rw [scale,map_inv₀]
  exact hy

theorem third_grows_of_tail (h : Valid 5 P) (hs : Start P e b)
    (hx : scale ι (P.u 0) e ∈ cut (PhaseFrac n) b P 5)
    (ha : ∀ i < 5, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (hd : DifferentMarks (P.suffix 1)) (hn : ¬ Recovers (P.suffix 1) 4) :
    cut (PhaseFrac n) b P 3 ≠ cut (PhaseFrac n) b P 2 := by
  intro he
  have h3 := h.prefix (by decide : 3 ≤ 5)
  have h2 := h3.prefix (by decide : 2 ≤ 3)
  have hv := h3.suffix (by decide : 1+2 ≤ 3)
  obtain ⟨a,c,ha',hc,hj⟩ := hv.full
  obtain ⟨f,d,hf,hl,hk⟩ := hv.full_at 1 (by decide)
  have ht : Start (P.suffix 1) a c := ⟨ha',hc,hj⟩
  have hu : Start ((P.suffix 1).suffix 1) f d := ⟨hf,hl,hk⟩
  have hg := hd.strict hv ht hu (fun i hi => ha (1+i) (by omega))
  have hle : (pathField ℂ φ b 3 P).toSubfield ≤ (pathField ℂ φ b 2 P).toSubfield := by
    rw [pathField_complex_eq,pathField_complex_eq]
    exact (congrArg (complexifySubfield n) he).le
  rw [pathField_split_C n h3 (by decide : 1 ≤ 3) hs.first hs.chart ht.first ht.chart,
    pathField_split_C n h2 (by decide : 1 ≤ 2) hs.first hs.chart ht.first ht.chart] at hle
  have hh := (sup_le_iff.mp hle).2
  change (pathField ℂ φ c 2 (P.suffix 1)).toSubfield ≤ _ at hh
  rw [pathField_split_C n hv (by decide : 1 ≤ 2) ht.first ht.chart hu.first hu.chart] at hh
  rcases h2.adjacent_simple hs ht (fun i hi => ha i (by omega)) with heq|hp
  · exact hg.not_ge (hh.trans heq.ge)
  apply hn
  apply drop_recovered_head (q := 4) h hs ht hx
  have hs' := hp.eq_of_le hg hh
  have hm : singleField P b ≤ (pathField ℂ φ c 2 (P.suffix 1)).toSubfield := by
    rw [pathField_split_C n hv (by decide : 1 ≤ 2) ht.first ht.chart hu.first hu.chart]
    exact le_sup_left.trans hs'.le
  exact hm.trans (path_mono _ _ _ (by decide : 2 ≤ 4))

end Ivrii.Formal
