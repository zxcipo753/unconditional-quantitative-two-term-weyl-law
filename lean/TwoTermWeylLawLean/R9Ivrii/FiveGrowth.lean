module
public import TwoTermWeylLawLean.R9Ivrii.FiveEnds

/-! # Growth of the three-mark prefix of a five-reflection identity -/

public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n : ℕ} {P : Path n} {g : Motion n} {e a : Axes n} {b c : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

theorem five_head_essential (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (hne : action 5 P g ≠ 0) (hs : Start P e b) (ht : Start (P.suffix 1) a c) :
    ¬ (pathField ℂ φ b 1 P).toSubfield ≤ (pathField ℂ φ c 3 (P.suffix 1)).toSubfield := by
  intro he
  have hx := orientation_at_cut_C (q := 4) hn h hi hne hs (by decide : 1 ≤ 4) a
  rw [pathField_split_C n (h.prefix (by decide : 4 ≤ 5)) (by decide : 1 ≤ 4)
    hs.first hs.chart ht.first ht.chart,sup_eq_right.mpr he,pathField_complex_eq] at hx
  apply three_algebraic_exclude hn (h.suffix (by decide : 1+3 ≤ 5)) ht
    (fun i hlt => five_algebraic hn h hi hne (1+i) (by omega))
  apply imaginary_descent (fracToAlg n) (phaseI_sq n) (phase_real n)
  rw [scale,map_inv₀]
  exact hx

theorem five_pair_strict (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (hne : action 5 P g ≠ 0) (hs : Start P e b) (ht : Start (P.suffix 1) a c) :
    (pathField ℂ φ b 1 P).toSubfield < (pathField ℂ φ b 2 P).toSubfield := by
  refine lt_of_le_not_ge ?_ ?_
  · exact path_mono _ _ _ (by decide : 1 ≤ 2)
  intro he
  have h₀ := (h.prefix (by decide : 1 ≤ 5)).simple_outgoing hs ht
    (fun ha => five_algebraic hn h hi hne 0 (by decide)
      (.inl ((h.nonalgebraic_at (by decide : 0 < 5)).mp ha)))
    (fun hp => five_algebraic hn h hi hne 0 (by decide) (.inr hp))
  have h₁ := (h.suffix (by decide : 1+1 ≤ 5)).simple_contact ht
    (fun ha => five_algebraic hn h hi hne 1 (by decide)
      (.inl ((h.nonalgebraic_at (by decide : 1 < 5)).mp ha)))
    (fun hp => five_algebraic hn h hi hne 1 (by decide) (.inr hp))
  rw [pathField_split_C n (h.prefix (by decide : 2 ≤ 5)) (by decide : 1 ≤ 2)
    hs.first hs.chart ht.first ht.chart] at he
  apply five_head_essential hn h hi hne hs ht
  rw [h₀.eq_of_le h₁.1 (sup_le_iff.mp he).2]
  exact path_mono _ _ _ (by decide : 1 ≤ 3)

theorem five_middle_strict (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (hne : action 5 P g ≠ 0) (ht : Start (P.suffix 1) a c) :
    (pathField ℂ φ c 1 (P.suffix 1)).toSubfield <
      (pathField ℂ φ c 2 (P.suffix 1)).toSubfield := by
  obtain ⟨s,hp⟩ := hi.2
  have hA : Valid 5 (P.cycle 4 g s) := h.cycle hi.1 hp
  have hne' : action 5 (P.cycle 4 g s) g ≠ 0 := by
    rw [cycle_action (q := 4) h hi.1 hp]; exact hne
  obtain ⟨f,d,hf,hd,hj⟩ := hA.full_at 1 (by decide)
  have hg := five_pair_strict hn hA (cycle_identity _ _ _ _) hne'
    (show Start (P.cycle 4 g s) a c from ⟨ht.first,ht.chart,ht.jac⟩)
    (show Start ((P.cycle 4 g s).suffix 1) f d from ⟨hf,hd,hj⟩)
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
  unfold pathField at hg ⊢
  rwa [heq 2 le_rfl,heq 1 (by decide)] at hg

theorem five_third_grows (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (hne : action 5 P g ≠ 0) (hs : Start P e b) (hl : HighMirror (P.graph 0)) :
    cut (PhaseFrac n) b P 3 ≠ cut (PhaseFrac n) b P 2 := by
  intro he
  obtain ⟨a,c,ha,hc,hj⟩ := h.full_at 1 (by decide)
  have ht : Start (P.suffix 1) a c := ⟨ha,hc,hj⟩
  have h₀ := h.prefix (by decide : 1 ≤ 5)
  have h₁ := h.suffix (by decide : 1+1 ≤ 5)
  obtain ⟨F,hz,hir,hd,_⟩ := h₁.contact_equation (five_algebraic hn h hi hne 1 (by decide))
  have hci : AlgebraicIndependent ℂ (phaseEmb n ∘ c) :=
    ((independent_of_jacobian ht.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hw := scale_square («ι» := φ) (phaseEmb_injective n) ht.first
    (fun i => (ht.chart i).1) (h₁.unit 0 (Nat.zero_le _))
  have hp := ((h₀.high_outgoing hs ht hl).over_algebraic
    (h₁.algebraic_sheet ht ⟨F,hz,hir,hd⟩) hci hw).primitive
  have hg := five_middle_strict hn h hi hne ht
  have hle : (pathField ℂ φ b 3 P).toSubfield ≤ (pathField ℂ φ b 2 P).toSubfield := by
    rw [pathField_complex_eq,pathField_complex_eq]
    exact (congrArg (complexifySubfield n) he).le
  rw [pathField_split_C n (h.prefix (by decide : 3 ≤ 5)) (by decide : 1 ≤ 3)
    hs.first hs.chart ha hc,pathField_split_C n (h.prefix (by decide : 2 ≤ 5))
      (by decide : 1 ≤ 2) hs.first hs.chart ha hc] at hle
  have hsub := (sup_le_iff.mp hle).2
  rcases hp with heq | hsimp
  · exact hg.not_ge (hsub.trans heq.ge)
  apply five_head_essential hn h hi hne hs ht
  have hsame := hsimp.eq_of_le hg hsub
  exact (le_sup_left.trans hsame.le).trans
    (show (pathField ℂ φ c 2 (P.suffix 1)).toSubfield ≤
      (pathField ℂ φ c 3 (P.suffix 1)).toSubfield from path_mono _ _ _ (by decide : 2 ≤ 3))

theorem formal_five_rear (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (h3 : LightMark (P.p 3)) (h4 : LightMark (P.p 4)) : action 5 P g = 0 := by
  by_contra hne
  obtain ⟨e,b,he,hb,hj⟩ := h.full
  have hs : Start P e b := ⟨he,hb,hj⟩
  have ha := five_algebraic hn h hi hne
  rcases (h.prefix (by decide : 1 ≤ 5)).high_or_light (ha 0 (by decide)) with hl|hl
  · have H := hs.algebraic_pair hn (h.prefix (by decide))
      (fun i h' => ha i (by omega)) (five_grows hn h hi hne hs)
    exact H.last.exclude_two hn (h.prefix (by decide)) hs h3 h4
      (five_third_grows hn h hi hne hs hl) (orientation_at_cut (q := 4) (PhaseFrac n) hn h hi hne hs)
  · exact hne (formal_five_ends hn h hi hl h4)

end Ivrii.Formal
