module
public import TwoTermWeylLawLean.R9Ivrii.SevenFree

/-! # Every four-contact window of a length-seven exception recovers -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)


theorem Seven.prefix (h : Seven P g) (hn : 1 ≤ n) : Recovers P 4 :=
  recover_opposite (r := 4) (s := 3) hn h.valid h.closes h.nonzero (by decide) (by decide)
    (fun i hi => h.nonlinear hn (4+i) (by omega))
    (fun i hi hh => h.algebraic hn (4+i) (by omega) (.inl hh))

theorem Seven.second (h : Seven P g) (hn : 1 ≤ n) : Recovers (P.suffix 1) 4 := by
  obtain ⟨s,hs⟩ := h.next
  obtain ⟨e,b,ht,hx⟩ := hs.prefix hn
  have heq : marks (P.cycle 6 g s) 4 = marks (P.suffix 1) 4 := by
    ext x
    unfold marks
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    simp only [Path.cycle,Path.suffix,show i+1 ≤ 6 by omega,show i < 6 by omega,ite_true,
      Nat.add_comm 1 i,Nat.add_comm 1 (i+1)]
  refine ⟨e,b,⟨ht.first,ht.chart,ht.jac⟩,?_⟩
  unfold cut pathField at *
  rwa [heq] at hx

theorem Seven.different (h : Seven P g) (hn : 1 ≤ n) : DifferentMarks (P.suffix 1) := by
  intro e b a c hs ht he
  have hv := h.valid.suffix (by decide : 1+4 ≤ 7)
  have hh := four_grows hn hv hs (fun i hi => h.algebraic hn (1+i) (by omega))
    (h.nonlinear hn 3 (by decide)) ((h.second hn).at_start hv hs)
  apply hh
  exact Subfield.ext fun x => by
    constructor
    · intro hx
      have hy := imaginaryBase_mem (fracToAlg n) (phaseI n) hx
      change fracToAlg n x ∈ complexifySubfield n (pathField ℝ ι b 2 (P.suffix 1)).toSubfield at hy
      rw [← pathField_complex_eq,pathField_split_C n (hv.prefix (by decide : 2 ≤ 4))
        (by decide : 1 ≤ 2) hs.first hs.chart ht.first ht.chart] at hy
      change fracToAlg n x ∈ singleField (P.suffix 1) b ⊔ singleField ((P.suffix 1).suffix 1) c at hy
      rw [← he,sup_idem] at hy
      unfold singleField at hy
      rw [pathField_complex_eq] at hy
      exact imaginary_descent (fracToAlg n) (phaseI_sq n) (phase_real n) hy
    · exact fun hx => path_mono _ _ _ (by decide : 1 ≤ 2) hx

theorem third_grows_four (h : Valid 4 P) (hs : Start P e b)
    (hx : scale ι (P.u 0) e ∈ cut (PhaseFrac n) b P 4)
    (ha : ∀ i < 4, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (hd : DifferentMarks (P.suffix 1)) (hn : ¬ Recovers (P.suffix 1) 3) :
    cut (PhaseFrac n) b P 3 ≠ cut (PhaseFrac n) b P 2 := by
  intro he
  have h3 := h.prefix (by decide : 3 ≤ 4)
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
  apply drop_recovered_head (q := 3) h hs ht hx
  have hs' := hp.eq_of_le hg hh
  have hm : singleField P b ≤ (pathField ℂ φ c 2 (P.suffix 1)).toSubfield := by
    rw [pathField_split_C n hv (by decide : 1 ≤ 2) ht.first ht.chart hu.first hu.chart]
    exact le_sup_left.trans hs'.le
  exact hm.trans (path_mono _ _ _ (by decide : 2 ≤ 3))


theorem Seven.ends (h : Seven P g) (hn : 1 ≤ n) (ha : LightMark (P.p 1))
    (hd : LightMark (P.p 4)) : False :=
  four_light_ends hn (h.valid.prefix (by decide)) (fun i hi => h.algebraic hn i (by omega))
    ha hd (h.different hn) (h.prefix hn)

theorem Seven.rear (h : Seven P g) (hn : 1 ≤ n) (hc : LightMark (P.p 3))
    (hd : LightMark (P.p 4)) : False := by
  obtain ⟨e,b,hs,hx⟩ := h.prefix hn
  have hv := h.valid.prefix (by decide : 4 ≤ 7)
  have hp := fun i (hi : i < 2) => h.algebraic hn i (by omega)
  have H := hs.algebraic_pair hn (hv.prefix (by decide)) hp
    (four_grows hn hv hs hp (h.nonlinear hn 2 (by decide)) hx)
  apply H.last.exclude_two hn hv hs hc hd _ hx
  apply third_grows_four hv hs hx (fun i hi => h.algebraic hn i (by omega)) (h.different hn)
  rintro ⟨a,c,ht,hy⟩
  exact three_nonplanar hn (hv.suffix (by decide : 1+3 ≤ 4)) ht
    (h.nonlinear hn 2 (by decide)) hy

end Ivrii.Formal
