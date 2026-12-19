module
public import TwoTermWeylLawLean.R9Ivrii.LayerCriterion

/-! # Three algebraic contacts with an arbitrarily long intervening free block -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc RegularWord
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a : Axes n} {b c : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

theorem Valid.nonlinear_split (h : Valid 1 P) (hs : Start P e b)
    (ha : ¬ PlaneOrNonalgebraic (P.graph 0) (P.p 1)) :
    ∃ N m δ, SymSplit (lineField ℂ φ b).toSubfield
      (pathField ℂ φ b 1 P).toSubfield N m δ ∧ scale φ (P.u 0) e ∉ N := by
  obtain ⟨F,hz,hir,hd,_⟩ := h.contact_equation ha
  obtain ⟨δ,s⟩ := h.symmetric_contact hs hz hir hd
  obtain ⟨_,⟨w⟩⟩ := h.section_tangent hs hz hir hd
  have hc : AlgebraicIndependent ℂ (phaseEmb n ∘ b) :=
    ((independent_of_jacobian hs.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hy := (h.incidence 0 Nat.one_pos).section_root
    (fun j => (incident_shift_coordinates h hs.chart j).2) hz
  exact ⟨_,_,δ,s,w.no_direction hc hir hd hy
    (scale_square («ι» := φ) (phaseEmb_injective n)
      hs.first (fun i => (hs.chart i).1) (h.unit 0 (Nat.zero_le _)))⟩

theorem long_bridge_exclude (h : Valid (q+3) P) (hs : Start P e b)
    (hA : HighMirror (P.graph 0)) (hB : NonquadricMirror (P.graph 1))
    (hC : ∀ i < q, (P.graph (2+i)).nonalgebraic)
    (hD : ¬ PlaneOrNonalgebraic (P.graph (q+2)) (P.p (q+3))) :
    scale ι (P.u 0) e ∉ cut (PhaseFrac n) b P (q+3) := by
  let Q := (P.suffix 1).suffix 1
  have h0 := h.prefix (by omega : 1 ≤ q+3)
  have h3 := h.suffix (by omega : 1+(q+2) ≤ q+3)
  have h23 : Valid (q+1) Q := h3.suffix (by omega : 1+(q+1) ≤ q+2)
  have h₁ := h3.prefix (by omega : 1 ≤ q+2)
  have h₂ := h23.prefix (Nat.le_succ _)
  have h₃ := h23.suffix (le_refl (q+1))
  obtain ⟨a,c,ha,hc,hj⟩ := h3.full
  obtain ⟨f,d,hf,hd,hk⟩ := h23.full
  obtain ⟨k,t,ht,hl,hj'⟩ := h₃.full
  have hs1 : Start (P.suffix 1) a c := ⟨ha,hc,hj⟩
  have hs2 : Start Q f d := ⟨hf,hd,hk⟩
  have hs3 : Start (Q.suffix q) k t := ⟨ht,hl,hj'⟩
  have hc' : AlgebraicIndependent ℂ (phaseEmb n ∘ c) :=
    ((independent_of_jacobian hs1.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hz' := scale_square («ι» := φ) (phaseEmb_injective n)
    hs1.first (fun i => (hs1.chart i).1) (h₁.unit 0 (Nat.zero_le _))
  obtain ⟨N,m,δ,hm,sB,_⟩ := h₁.back.nonquadric_sheet
    (show Start ((P.suffix 1).back 1) f d from ⟨hf,hd,hk⟩) hB
  obtain ⟨F,hz,hir,hdeg⟩ := hB
  have hab := (h0.high_outgoing hs hs1 hA).over_algebraic
    (h₁.algebraic_sheet hs1 ⟨F,hz,hir,by omega⟩) hc' hz'
  have he : ¬ PlaneOrNonalgebraic ((Q.suffix q).graph 0) ((Q.suffix q).p 1) := by
    simpa only [Q,Path.suffix,Nat.add_zero,show 1+(1+q) = q+2 by omega,
      show 1+(1+(q+1)) = q+3 by omega] using hD
  obtain ⟨T,r,ε,sD,ho⟩ := h₃.nonlinear_split hs3 he
  rw [← pathField_reverse_C n h₁ ha hc hf hd] at sB
  have hw (i) (hi : i < q) : (Q.graph i).nonalgebraic := by
    change (P.graph (1+(1+i))).nonalgebraic
    rw [show 1+(1+i) = 2+i by omega]
    exact hC i hi
  have hr := regular_path h₂ hs2 hw
  have hr' := regular_path h₂.back (show Start (Q.back q) k t from ⟨ht,hl,hj'⟩)
    (fun i hi => hw (q-(i+1)) (by omega))
  rw [← pathField_reverse_C n h₂ hf hd ht hl] at hr'
  have hsq := (scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
    hs3.first (fun i => (hs3.chart i).1)).square (h₃.unit 0 (Nat.zero_le _))
  intro hx
  have hy : scale φ (P.u (q+2)) k ∈ (pathField ℂ φ b (q+3) P).toSubfield := by
    rw [pathField_complex_eq]
    have hu := imaginaryBase_mem (fracToAlg n) (phaseI n)
      (scale_at_earlier_cut (PhaseFrac n) hs h (Nat.le_succ (q+2)) hx k)
    rw [scale,map_inv₀] at hu
    exact hu
  rw [pathField_split_C n h (by omega : 1 ≤ q+3) hs.first hs.chart ha hc,
    show q+3-1 = q+2 by omega,pathField_split_C n h3 (by omega : 1 ≤ q+2) ha hc hf hd,
    show q+2-1 = q+1 by omega] at hy
  change _ ∈ _ ⊔ (_ ⊔ (pathField ℂ φ d (q+1) Q).toSubfield) at hy
  rw [pathField_split_C n h23 (Nat.le_succ q) hf hd ht hl,Nat.add_sub_cancel_left] at hy
  apply free_bridge hab sB hm sD hr hr' hsq ho
  change scale φ (P.u (1+(1+(q+0)))) k ∈ _
  rwa [show 1+(1+(q+0)) = q+2 by omega]

theorem formal_long_bridge (hn : 1 ≤ n) (h : Valid (q+4) P) (hi : IdentityOnLines (q+4) P g)
    (hA : HighMirror (P.graph 0)) (hB : NonquadricMirror (P.graph 1))
    (hC : ∀ i < q, (P.graph (2+i)).nonalgebraic)
    (hD : ¬ PlaneOrNonalgebraic (P.graph (q+2)) (P.p (q+3))) : action (q+4) P g = 0 := by
  obtain ⟨e,b,he,hb,hj⟩ := h.full
  have hs : Start P e b := ⟨he,hb,hj⟩
  by_contra hne
  exact long_bridge_exclude (h.prefix (Nat.le_succ _)) hs hA hB hC hD
    (orientation_at_cut (q := q+3) (PhaseFrac n) hn h hi hne hs)

end Ivrii.Formal
