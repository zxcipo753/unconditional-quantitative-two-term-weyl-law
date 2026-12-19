module
public import TwoTermWeylLawLean.R9Ivrii.PrimitiveContact

/-! # Constraints on the marking fields of four successive reflections -/

public section
noncomputable section
namespace Ivrii.Formal
open NullArc

variable {n q : ℕ} {P : Path n} {g : Motion n} {e a : Axes n} {c b : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

theorem two_marks_nonsquare_C (hn : 1 ≤ n) (h : Valid 2 P) (hs : Start P e c) :
    scale φ (P.u 0) e ∉ (pathField ℂ φ c 2 P).toSubfield := by
  rw [pathField_complex_eq]
  intro he
  apply two_marks_nonsquare (PhaseFrac n) hn h hs.first hs.chart hs.jac
  refine imaginary_descent (E := (pathField ℝ ι c 2 P).toSubfield) (x := scale ι (P.u 0) e) (fracToAlg n) (phaseI_sq n) (phase_real n) ?_
  rw [scale, map_inv₀]
  exact he

theorem orientation_at_cut_C (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hne : action (q+1) P g ≠ 0) (hs : Start P e c)
    {r : ℕ} (hr : r ≤ q) (a : Axes n) :
    scale φ (P.u r) a ∈ (pathField ℂ φ c q P).toSubfield := by
  rw [pathField_complex_eq]
  have hx := scale_at_earlier_cut (PhaseFrac n) hs (h.prefix (Nat.le_succ _)) hr
    (orientation_at_cut (PhaseFrac n) hn h hi hne hs) a
  have hm := imaginaryBase_mem (fracToAlg n) (phaseI n) hx
  rw [scale, map_inv₀] at hm
  exact hm

/-- The first two reflections and the closing reflection can be arbitrary. -/
theorem formal_separate_interior (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hs : Start P e c)
    (ha : ∀ i, 2 ≤ i → i < q → (P.graph i).nonalgebraic ∨ SeparateSection P c i) :
    action (q+1) P g = 0 := by
  by_cases hq : 2 ≤ q
  · by_contra hne
    have hp (i) (hl : 2 ≤ i) (hu : i ≤ q) :
        PreservesSquares (pathField ℂ φ c 2 P).toSubfield (pathField ℂ φ c i P).toSubfield := by
      induction i, hl using Nat.le_induction with
      | base => exact .refl _
      | succ i hl ih =>
        exact (ih (by omega)).trans ((h.prefix (by omega : i+1 ≤ q+1)).contact_preserves
          hs (ha i hl hu))
    apply two_marks_nonsquare_C hn (h.prefix (by omega)) hs
    apply (hp q hq le_rfl).2 _ (orientation_at_cut_C hn h hi hne hs (Nat.zero_le _) e)
    exact line_le_path ((scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
      hs.first (fun i => (hs.chart i).1)).square (h.unit 0 (Nat.zero_le _)))
  · exact formal_upto_three hn (by omega) h hi

theorem three_grows (hn : 1 ≤ n) (h : Valid 3 P) (hs : Start P e c)
    (hp : ∀ i < 2, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (hm : scale ι (P.u 0) e ∈ cut (PhaseFrac n) c P 3) :
    cut (PhaseFrac n) c P 2 ≠ cut (PhaseFrac n) c P 1 := by
  intro he
  obtain ⟨a,b,hb,hl,hj⟩ := h.full_at 1 (by decide)
  have ht : Start (P.suffix 1) a b := ⟨hb,hl,hj⟩
  have heq := (h.prefix (by decide : 2 ≤ 3)).equal_pair hs ht
    (fun i h2 ha => hp i h2 (.inl ((h.nonalgebraic_at (by omega : i < 3)).mp ha)))
    (fun i h2 ha => hp i h2 (.inr ha)) he
  have hy := scale_at_earlier_cut (PhaseFrac n) hs h (by decide : 1 ≤ 3) hm a
  have hx := imaginaryBase_mem (fracToAlg n) (phaseI n) hy
  rw [scale, map_inv₀] at hx
  change scale φ (P.u 1) a ∈ complexifySubfield n (pathField ℝ ι c 3 P).toSubfield at hx
  rw [← pathField_complex_eq, pathField_split_C n h (by decide : 1 ≤ 3)
    hs.first hs.chart ht.first ht.chart, heq,
    sup_eq_right.mpr (show (pathField ℂ φ b 1 (P.suffix 1)).toSubfield ≤
      (pathField ℂ φ b 2 (P.suffix 1)).toSubfield from path_mono _ _ _ (by decide : 1 ≤ 2))] at hx
  exact two_marks_nonsquare_C hn (h.suffix (by decide : 1+2 ≤ 3)) ht hx

theorem three_exclude (hn : 1 ≤ n) (h : Valid 3 P) (hs : Start P e c)
    (hp : ∀ i < 2, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (h1 : LightMark (P.p 2)) (h2 : LightMark (P.p 3)) :
    scale ι (P.u 0) e ∉ cut (PhaseFrac n) c P 3 := by
  intro hx
  have H := hs.arbitrary (PhaseFrac n) hn (h.prefix (by decide : 1 ≤ 3))
  exact H.last.exclude_two hn h hs h1 h2 (three_grows hn h hs hp hx) hx

theorem formal_four_interior (hn : 1 ≤ n) (h : Valid 4 P) (hi : IdentityOnLines 4 P g)
    (h1 : LightMark (P.p 2)) (h2 : LightMark (P.p 3)) : action 4 P g = 0 := by
  obtain ⟨e,c,he,hl,hj⟩ := h.full
  have hs : Start P e c := ⟨he,hl,hj⟩
  by_contra hne
  exact three_exclude hn (h.prefix (by decide)) hs
    (fun i h' => four_algebraic hn h hi hne i (by omega)) h1 h2
    (orientation_at_cut (q := 3) (PhaseFrac n) hn h hi hne hs)

theorem formal_four_front (hn : 1 ≤ n) (h : Valid 4 P) (hi : IdentityOnLines 4 P g)
    (h0 : LightMark (P.p 1)) (h1 : LightMark (P.p 2)) : action 4 P g = 0 := by
  obtain ⟨e,c,he,hl,hj⟩ := h.full_at 3 (by decide)
  have hr : Start (P.back 3) e c := ⟨he,hl,hj⟩
  obtain ⟨a,b,ha,hb,hk⟩ := h.full
  have hs : Start P a b := ⟨ha,hb,hk⟩
  have hv := h.prefix (by decide : 3 ≤ 4)
  by_contra hne
  have hx := (reversed_field (PhaseFrac n) hv ha hb he hl).2.mp
    (orientation_at_cut (q := 3) (PhaseFrac n) hn h hi hne hs)
  apply three_exclude hn hv.back hr _ h1 h0 hx
  intro i h'
  rw [P.back_contact (by omega : i < 3)]
  exact four_algebraic hn h hi hne (3-(i+1)) (by omega)

theorem formal_four_rear (hn : 1 ≤ n) (h : Valid 4 P) (hi : IdentityOnLines 4 P g)
    (h2 : LightMark (P.p 3)) (h3 : LightMark (P.p 4)) : action 4 P g = 0 := by
  have hz := formal_four_front hn h.back (reverse_identity (q := 3) h hi) h3 h2
  rw [reverse_action hi] at hz
  exact neg_eq_zero.mp hz

end Ivrii.Formal
