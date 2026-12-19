module
public import TwoTermWeylLawLean.R9Ivrii.StripedHigh

/-! # The two normal closures at an intervening free mark -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

open RegularWord
theorem Valid.high_split (h : Valid 1 P) (hs : Start P e b) (ha : HighMirror (P.graph 0)) :
    ∃ N m δ, 4 ≤ m ∧ SymSplit (lineField ℂ φ b).toSubfield
      (singleField P b) N m δ ∧ scale φ (P.u 0) e ∉ N := by
  obtain ⟨F,hz,hir,hd⟩ := ha
  obtain ⟨δ,s⟩ := h.symmetric_contact hs hz hir (by omega)
  obtain ⟨_,⟨w⟩⟩ := h.section_tangent hs hz hir (by omega)
  have hc : AlgebraicIndependent ℂ (phaseEmb n ∘ b) :=
    ((independent_of_jacobian hs.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hy := (h.incidence 0 Nat.one_pos).section_root
    (fun j => (incident_shift_coordinates h hs.chart j).2) hz
  exact ⟨_,_,δ,hd,s,w.no_direction hc hir (by omega) hy
    (scale_square («ι» := φ) (phaseEmb_injective n)
      hs.first (fun i => (hs.chart i).1) (h.unit 0 (Nat.zero_le _)))⟩

theorem free_wings (h : Valid 3 P) (hs : Start P e b)
    (ht : Start (P.suffix 1) a c) (hu : Start ((P.suffix 1).suffix 1) f d)
    (hA : HighMirror (P.graph 0)) (hB : FreePos P 1) (hC : HighMirror (P.graph 2)) :
    let A := singleField P b
    let B := singleField (P.suffix 1) c
    let C := singleField ((P.suffix 1).suffix 1) d
    let z := scale φ (P.u 1) a
    z^2 ∈ B ∧ (∃ m, 4 ≤ m ∧ Wing B A z m) ∧ (∃ m, 4 ≤ m ∧ Wing B C z m) := by
  intro A B C z
  have h1 := h.prefix (by decide : 1 ≤ 3)
  have h12 := h.suffix (by decide : 1+2 ≤ 3)
  have h₁ := h12.prefix (by decide : 1 ≤ 2)
  have h₂ := h12.suffix (by decide : 1+1 ≤ 2)
  have hf := (h.nonalgebraic_at (by decide : 1 < 3)).mpr hB
  obtain ⟨N,m,δ,hm,sA,ho⟩ := h1.back.high_split
    (show Start (P.back 1) a c from ⟨ht.first,ht.chart,ht.jac⟩) hA
  obtain ⟨T,r,ε,hr,sC,ho'⟩ := h₂.high_split hu hC
  unfold singleField at sA
  rw [← pathField_reverse_C n h1 hs.first hs.chart ht.first ht.chart] at sA
  have hl := regular_path h₁ ht (fun i hi => by
    obtain rfl : i = 0 := by omega
    exact hf)
  have hg := regular_path h₁.back
    (show Start ((P.suffix 1).back 1) f d from ⟨hu.first,hu.chart,hu.jac⟩) (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact hf)
  rw [← pathField_reverse_C n h₁ ht.first ht.chart hu.first hu.chart] at hg
  have hz := (scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
    ht.first (fun i => (ht.chart i).1)).square (h₁.unit 0 (Nat.zero_le _))
  have hw := (scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
    hu.first (fun i => (hu.chart i).1)).square (h₂.unit 0 (Nat.zero_le _))
  refine ⟨hl.1 hz,⟨m,hm,_,δ,sA.regular_base_change hl.1 hl.2,?_⟩,
    ⟨r,hr,_,ε,sC.regular_base_change hg.1 hg.2,?_⟩⟩
  · intro hx
    apply ho
    apply (StableSquares.regular hl).2 _ sA.normal _ hz
    rw [sup_comm]
    exact hx
  intro hx
  have he := (Start.transport h₁ ht hu (show B ≤ T ⊔ B from le_sup_right)).mp hx
  apply ho'
  apply (StableSquares.regular hg).2 _ sC.normal _ hw
  rw [sup_comm]
  exact he

end Ivrii.Formal
