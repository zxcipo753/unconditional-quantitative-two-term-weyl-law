module
public import TwoTermWeylLawLean.R9Ivrii.FiveWord

/-! # Two separated light contacts in a signed word of length five -/

public section
noncomputable section
namespace Ivrii.Formal
open NullArc

variable {n : ℕ} {P : Path n} {g : Motion n} {e : Axes n} {b : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

theorem five_algebraic (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (hne : action 5 P g ≠ 0) (i : ℕ) (hle : i < 5) :
    ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)) :=
  fun hm => hne (formal_five_free hn h hi hle hm)

/-- Losing the second mark would identify the two individual marked fields.
Three consecutive algebraic marks would then recover orientation. -/
theorem five_grows (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (hne : action 5 P g ≠ 0) (hs : Start P e b) :
    cut (PhaseFrac n) b P 2 ≠ cut (PhaseFrac n) b P 1 := by
  intro he
  obtain ⟨a,c,ha,hc,hj⟩ := h.full_at 1 (by decide)
  have ht : Start (P.suffix 1) a c := ⟨ha,hc,hj⟩
  have hn' := five_algebraic hn h hi hne
  have heq := (h.prefix (by decide : 2 ≤ 5)).equal_pair hs ht
    (fun i hi' ha => hn' i (by omega) (.inl ((h.nonalgebraic_at (by omega : i < 5)).mp ha)))
    (fun i hi' ha => hn' i (by omega) (.inr ha)) he
  have hx := orientation_at_cut_C (q := 4) hn h hi hne hs (by decide : 1 ≤ 4) a
  rw [pathField_split_C n (h.prefix (by decide : 4 ≤ 5)) (by decide : 1 ≤ 4)
    hs.first hs.chart ha hc,heq,
    sup_eq_right.mpr (show (pathField ℂ φ c 1 (P.suffix 1)).toSubfield ≤
      (pathField ℂ φ c 3 (P.suffix 1)).toSubfield from path_mono _ _ _ (by decide : 1 ≤ 3)),
    pathField_complex_eq] at hx
  apply three_algebraic_exclude hn (h.suffix (by decide : 1+3 ≤ 5)) ht
    (fun i hlt => hn' (1+i) (by omega))
  apply imaginary_descent (fracToAlg n) (phaseI_sq n) (phase_real n)
  rw [scale,map_inv₀]
  exact hx

theorem formal_five_ends (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (hl : LightMark (P.p 1)) (hr : LightMark (P.p 4)) : action 5 P g = 0 := by
  by_contra hne
  obtain ⟨e,b,he,hb,hj⟩ := h.full
  obtain ⟨a,c,ha,hc,hk⟩ := h.full_at 1 (by decide)
  have hs : Start P e b := ⟨he,hb,hj⟩
  have ht : Start (P.suffix 1) a c := ⟨ha,hc,hk⟩
  obtain ⟨s,hp⟩ := hi.2
  have hA : Valid 5 (P.cycle 4 g s) := h.cycle hi.1 hp
  have hne' : action 5 (P.cycle 4 g s) g ≠ 0 := by
    rw [cycle_action (q := 4) h hi.1 hp]; exact hne
  have ht' : Start (P.cycle 4 g s) a c := ⟨ha,hc,hk⟩
  have hg := five_grows hn hA (cycle_identity _ _ _ _) hne' ht'
  have heq (j : ℕ) (hj : j ≤ 2) :
      marks (P.cycle 4 g s) j = marks (P.suffix 1) j := by
    ext x
    unfold marks
    apply exists_congr
    intro i
    apply and_congr_right
    intro hii
    simp only [Path.cycle,Path.suffix,show i+1 ≤ 4 by omega,show i < 4 by omega,
      ite_true,Nat.add_comm 1 i,Nat.add_comm 1 (i+1)]
  have hg' : cut (PhaseFrac n) c (P.suffix 1) 2 ≠ cut (PhaseFrac n) c (P.suffix 1) 1 := by
    unfold cut pathField at *
    rwa [heq 2 le_rfl,heq 1 (by decide)] at hg
  have hv := h.suffix (by decide : 1+2 ≤ 5)
  have H := ht.algebraic_pair hn hv (fun i hlt => five_algebraic hn h hi hne (1+i) (by omega)) hg'
  have H' := H.prepend hn (h.prefix (by decide : 3 ≤ 5)) ht hs hl
  exact H'.exclude_light hn (h.prefix (by decide : 4 ≤ 5)) hs hr
    (scale_at_earlier_cut (PhaseFrac n) hs (h.prefix (by decide : 4 ≤ 5)) (by decide : 1 ≤ 4)
      (orientation_at_cut (q := 4) (PhaseFrac n) hn h hi hne hs) a)

end Ivrii.Formal
