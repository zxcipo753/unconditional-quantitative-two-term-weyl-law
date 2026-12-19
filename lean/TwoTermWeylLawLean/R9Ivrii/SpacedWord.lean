module
public import TwoTermWeylLawLean.R9Ivrii.DegreeInterval

/-! # Zero action for mixed words of any length with two unrestricted contacts -/
public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

variable {m : ℕ → ℕ}

/-- The line at the first cut may also see the unrestricted first contact.
Its whole splitting field is a permissible auxiliary field. -/
theorem stable_after_one (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hs : Start P e b) (ht : Start (P.suffix 1) a c)
    (hw : StableSquares (marked (P.suffix 1) c 0) (marked (P.suffix 1) c q)) :
    scale φ (P.u 1) a ∉ marked P b (q+1) := by
  have h₀ := h.prefix (by omega : 1 ≤ q+1)
  have hr : Start (P.back 1) a c := ⟨ht.first,ht.chart,ht.jac⟩
  have hc : AlgebraicIndependent ℂ (phaseEmb n ∘ c) :=
    ((independent_of_jacobian hr.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hs' := scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
    hr.first (fun i => (hr.chart i).1)
  have hz := hs'.square (h₀.back.unit 0 (Nat.zero_le _))
  have he := scale_square («ι» := φ) (phaseEmb_injective n)
    hr.first (fun i => (hr.chart i).1) (h₀.back.unit 0 (Nat.zero_le _))
  unfold marked at hw
  rw [path_zero] at hw
  intro hx
  unfold marked at hx
  by_cases hp : PlaneOrNonalgebraic (P.graph 0) (P.p 1)
  · have hl := h.left_free_layer hs ht hp
    rcases hl with ⟨_,hl⟩|⟨ht',_⟩
    · unfold marked at hl
      have H := hw.trans (.regular hl)
      have hm := H.2 _ (.refl _) _ hz ((show (pathField ℂ φ b (q+1) P).toSubfield ≤
        (pathField ℂ φ b (q+1) P).toSubfield ⊔ (lineField ℂ φ c).toSubfield from le_sup_left) hx)
      exact line_nonsquare hn hc hm he
    · omega
  obtain ⟨F,hz',hir,hd,_⟩ := h₀.back.contact_equation hp
  obtain ⟨δ,s⟩ := h₀.back.symmetric_contact hr hz' hir hd
  obtain ⟨_,⟨w⟩⟩ := h₀.back.section_tangent hr hz' hir hd
  have hy := (h₀.back.incidence 0 Nat.one_pos).section_root
    (fun i => (incident_shift_coordinates h₀.back hr.chart i).2) hz'
  have ho := w.no_direction hc hir hd hy he
  rw [pathField_split_C n h (by omega : 1 ≤ q+1) hs.first hs.chart ht.first ht.chart,
    pathField_reverse_C n h₀ hs.first hs.chart ht.first ht.chart,Nat.add_sub_cancel,sup_comm] at hx
  exact ho (hw.2 _ s.normal _ hz (sup_le_sup_left s.hHN _ hx))

theorem spaced_exclude (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hd : Spaced (P.suffix 1) q m) : ¬ Recovers P (q+1) := by
  rintro ⟨e,b,hs,hx⟩
  obtain ⟨a,c,ha,hc,hj⟩ := h.full_at 1 (by omega)
  have ht : Start (P.suffix 1) a c := ⟨ha,hc,hj⟩
  apply stable_after_one hn h hs ht (hd.stable (h.suffix (by omega)) ht)
  have hy := imaginaryBase_mem (fracToAlg n) (phaseI n)
    (scale_at_earlier_cut (PhaseFrac n) hs h (by omega : 1 ≤ q+1) hx a)
  rw [scale,map_inv₀] at hy
  rw [marked,pathField_complex_eq]
  exact hy

theorem formal_spaced (hn : 1 ≤ n) (hv : Valid (q+2) P)
    (hi : IdentityOnLines (q+2) P g) (hd : Spaced (P.suffix 1) q m) :
    action (q+2) P g = 0 := by
  by_contra he
  obtain ⟨e,b,hb,ha,hj⟩ := hv.full
  have hs : Start P e b := ⟨hb,ha,hj⟩
  exact spaced_exclude hn (hv.prefix (Nat.le_succ _)) hd
    ⟨e,b,hs,orientation_at_cut (q := q+1) (PhaseFrac n) hn hv hi he hs⟩

end Ivrii.Formal
