module
public import TwoTermWeylLawLean.R9Ivrii.SevenRun

/-! # A local splitting-field test for any recovering four-mark interval -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)


theorem Recovers.scale_at (hr : Recovers P q) (h : Valid q P) (hs : Start P e b)
    {i : ℕ} (hi : i ≤ q) (a : Axes n) :
    scale φ (P.u i) a ∈ (pathField ℂ φ b q P).toSubfield := by
  rw [pathField_complex_eq]
  have hx := scale_at_earlier_cut (PhaseFrac n) hs h hi (hr.at_start h hs) a
  have hm := imaginaryBase_mem (fracToAlg n) (phaseI n) hx
  rw [scale,map_inv₀] at hm
  exact hm

theorem recovering_window (hn : 1 ≤ n) (h : Valid 4 P) (hr : Recovers P 4)
    (hal : ∀ i < 4, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (ht : Start (P.suffix 1) a c)
    (hu : Start ((P.suffix 1).suffix 1) f d)
    (hv : Start (((P.suffix 1).suffix 1).suffix 1) k t)
    (hb : HighMirror (P.graph 1)) (hc : HighMirror (P.graph 2))
    {T : Subfield (PhaseAlg n)}
    (hd : SheetInside 3 (singleField ((P.suffix 1).suffix 1) d)
      (singleField ((P.suffix 1).suffix 1) d ⊔ singleField (((P.suffix 1).suffix 1).suffix 1) t) T) :
    singleField (P.suffix 1) c ≤ T := by
  obtain ⟨e,b,he,ha,hj⟩ := h.full
  have hs : Start P e b := ⟨he,ha,hj⟩
  have h1 := h.prefix (by decide : 1 ≤ 4)
  have h2 := h.suffix (by decide : 1+2 ≤ 4)
  have hB := h2.prefix (by decide : 1 ≤ 2)
  obtain ⟨F,hz,hir,hdeg,_⟩ := h1.contact_equation (hal 0 (by decide))
  have hA : SizedSheet 2 a (phaseEmb n ∘ c) (singleField P b) :=
    h1.algebraic_outgoing hs ht ⟨F,hz,hir,hdeg⟩
  have hind : AlgebraicIndependent ℂ (phaseEmb n ∘ c) :=
    ((independent_of_jacobian ht.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hz' := scale_square («ι» := φ) (phaseEmb_injective n)
    ht.first (fun i => (ht.chart i).1) (hB.unit 0 (Nat.zero_le _))
  obtain ⟨S,ho,_,hab,_⟩ := hA.shared (hB.high_sheet ht hb) le_rfl hind hz'
  obtain ⟨hcb,hbc,_⟩ := high_link h2 ht hu hb hc
  have hx := hr.scale_at h hs (by decide : 1 ≤ 4) a
  rw [four_fields (h.prefix (by decide)) hs ht hu hv] at hx
  refine overlap_forces hab ?_ ho hbc hcb hd ?_ hx
  · intro heq
    have hn' : ¬ Recovers (P.suffix 1) 3 := by
      rintro ⟨l,u,hu',hx'⟩
      exact three_nonplanar hn (h.suffix (by decide : 1+3 ≤ 4)) hu'
        (fun hp => hal 2 (by decide) (.inr hp)) hx'
    apply hn'
    apply drop_recovered_head (q := 3) h hs ht (hr.at_start h hs)
    exact (le_sup_left.trans heq.ge).trans
      (show singleField (P.suffix 1) c ≤ (pathField ℂ φ c 3 (P.suffix 1)).toSubfield from
        path_mono _ _ _ (by decide : 1 ≤ 3))
  · exact line_le_path ((scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
      ht.first (fun i => (ht.chart i).1)).square (hB.unit 0 (Nat.zero_le _)))

end Ivrii.Formal
