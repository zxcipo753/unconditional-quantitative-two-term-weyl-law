module
public import TwoTermWeylLawLean.R9Ivrii.MixedRecovery

/-! # Orientation is absent after three nonplanar contacts -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc RegularWord
variable {n q : ℕ} {P : Path n} {e a : Axes n} {b c : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

theorem three_free_high (hn : 1 ≤ n) (h : Valid 3 P) (hs : Start P e b)
    (hl : NonquadricMirror (P.graph 0)) (hf : (P.graph 1).nonalgebraic)
    (hr : ¬ PlaneOrNonalgebraic (P.graph 2) (P.p 3)) :
    scale ι (P.u 0) e ∉ cut (PhaseFrac n) b P 3 := by
  obtain ⟨a,c,ha,hc,hk⟩ := h.full_at 1 (by decide)
  have ht : Start (P.suffix 1) a c := ⟨ha,hc,hk⟩
  let Q := P.suffix 1
  have hv : Valid 2 Q := h.suffix (by decide : 1+2 ≤ 3)
  obtain ⟨f,d,hf',hd,hd'⟩ := hv.full_at 1 (by decide)
  have hu : Start (Q.suffix 1) f d := ⟨hf',hd,hd'⟩
  have hr' : Start (Q.back 1) f d := ⟨hf',hd,hd'⟩
  have h₀ := h.prefix (by decide : 1 ≤ 3)
  have h₁ := hv.prefix (by decide : 1 ≤ 2)
  have h₂ := hv.suffix (by decide : 1+1 ≤ 2)
  obtain ⟨N,m,δ,hm,s,ho⟩ := h₀.back.nonquadric_sheet
    (show Start (P.back 1) a c from ⟨ha,hc,hk⟩) hl
  obtain ⟨F,hz,hir,hdeg,_⟩ := h₂.contact_equation hr
  obtain ⟨ε,t⟩ := h₂.symmetric_contact hu hz hir hdeg
  have hreg := regular_path h₁ ht (fun i hi => by
    obtain rfl : i = 0 := by omega
    exact hf)
  have hreg' := regular_path h₁.back hr' (fun i hi => by
    obtain rfl : i = 0 := by omega
    exact hf)
  rw [← pathField_reverse_C n h₁ ht.first ht.chart hf' hd] at hreg'
  have hsq := (scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
    ht.first (fun i => (ht.chart i).1)).square (hv.unit 0 (Nat.zero_le _))
  have left := s.regular_base_change hreg.1 hreg.2
  have right := t.regular_base_change hreg'.1 hreg'.2
  have hkn := s.hEH.trans s.hHN
  have hfree := hreg.free.algebraic_ext hkn (isAlgebraic_of_symSplit s)
  have hnot : scale φ (P.u 1) a ∉ N ⊔ (pathField ℂ φ c 1 Q).toSubfield := by
    rw [sup_comm]
    intro hx
    apply ho
    apply hfree.regular_sup _ hx
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (A := PhaseAlg n) (⟨_,hkn hsq⟩ : N)
  have htwo := two_marks_nonsquare_C hn hv ht
  rw [pathField_split_C n hv (by decide : 1 ≤ 2) ht.first ht.chart hf' hd,sup_comm] at htwo
  have hno := left.exclude_sup hm (Or.inr right.simple) (hreg.1 hsq) hnot htwo
  rw [sup_assoc,sup_comm _ (pathField ℂ φ c 1 Q).toSubfield,sup_left_idem] at hno
  intro hx
  have hh : scale φ (P.u 1) a ∈ (pathField ℂ φ b 3 P).toSubfield := by
    rw [pathField_complex_eq]
    have hh := imaginaryBase_mem (fracToAlg n) (phaseI n)
      (scale_at_earlier_cut (PhaseFrac n) hs h (by decide : 1 ≤ 3) hx a)
    rw [scale,map_inv₀] at hh
    exact hh
  rw [pathField_split_C n h (by decide : 1 ≤ 3) hs.first hs.chart ha hc,
    pathField_reverse_C n h₀ hs.first hs.chart ha hc] at hh
  change scale φ (P.u 1) a ∈ _ ⊔ (pathField ℂ φ c 2 Q).toSubfield at hh
  rw [pathField_split_C n hv (by decide : 1 ≤ 2) ht.first ht.chart hf' hd] at hh
  exact hno hh

end Ivrii.Formal
