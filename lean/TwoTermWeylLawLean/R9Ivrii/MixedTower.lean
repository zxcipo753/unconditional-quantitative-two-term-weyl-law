module
public import TwoTermWeylLawLean.R9Ivrii.QuadraticOverlap

/-! # The mixed-path criterion with quadratic intersections -/
@[expose] public section
noncomputable section
namespace Ivrii
open Formal
namespace Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e : Axes n} {b : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

def QuadraticSection (P : Path n) (b : Vars n → R n) (q : ℕ) : Prop :=
  ∃ (a : Axes n) (v : Vars n → R n) (G : MvPolynomial (Axis n) ℝ),
    Start (P.suffix q) a v ∧ MvPolynomial.aeval (P.graph q).plot G = 0 ∧
    Irreducible (complexifyPoly (Axis n) G) ∧ 3 ≤ G.totalDegree ∧
    QuadraticOverlap (lineField ℂ φ v).toSubfield
      (sectionClosure a (phaseEmb n ∘ v) (complexifyPoly (Axis n) G)).toSubfield (marked P b q)

theorem SeparateSection.quadratic (hp : SeparateSection P b q) : QuadraticSection P b q := by
  obtain ⟨a,v,G,ht,hz,hir,hd,hdis⟩ := hp
  exact ⟨a,v,G,ht,hz,hir,hd,fun _ hS _ _ hy => hS (hdis _ hy.1 hy.2)⟩

theorem QuadraticSection.preserves (hp : QuadraticSection P b q) (h : Valid (q+1) P)
    (hs : Start P e b) : PreservesSquares (marked P b q) (marked P b (q+1)) := by
  obtain ⟨a,v,G,ht,hz,hir,hd,hdis⟩ := hp
  have hv := h.suffix (le_refl (q+1))
  obtain ⟨δ,s⟩ := hv.symmetric_contact ht hz hir (by omega)
  have hk : (lineField ℂ φ v).toSubfield ≤ (pathField ℂ φ b q P).toSubfield := by
    rw [lineField_complex_eq,pathField_complex_eq]
    exact complexifySubfield_mono n (ray_field_le_prefix (PhaseFrac n) h hs.first hs.chart hs.jac
      ht.first (incident_shift_coordinates h (a := a) (b := v) ht.chart) ht.jac)
  unfold marked
  rw [pathField_split_C n h (Nat.le_succ _) hs.first hs.chart ht.first ht.chart,
    Nat.add_sub_cancel_left,sup_comm]
  exact s.over_quadratic hd hk hdis

theorem no_quadratic_recovery (h : Valid (q+1) P) (hs : Start P e b)
    (hx : scale ι (P.u 0) e ∉ cut (PhaseFrac n) b P q)
    (hy : scale ι (P.u 0) e ∈ cut (PhaseFrac n) b P (q+1)) :
    ¬ QuadraticSection P b q := by
  intro hp
  have hx' : scale φ (P.u 0) e ∈ marked P b (q+1) := by
    rw [marked,pathField_complex_eq]
    have hm := imaginaryBase_mem (fracToAlg n) (phaseI n) hy
    rw [scale,map_inv₀] at hm
    exact hm
  have hsq := (scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
    hs.first (fun i => (hs.chart i).1)).square (h.unit 0 (Nat.zero_le _))
  have hz := (hp.preserves h hs).2 _ hx' (line_le_path hsq)
  rw [marked,pathField_complex_eq] at hz
  apply hx
  apply imaginary_descent (fracToAlg n) (phaseI_sq n) (phase_real n)
  rw [scale,map_inv₀]
  exact hz

def ExceptionalTower (q : ℕ) (P : Path n) : Prop :=
  ∀ e b, Start P e b → ∃ i, 2 ≤ i ∧ i < q ∧ RecoveryAt P b i ∧
    ¬ QuadraticSection P b i ∧ ¬ TowerLayer P b i

theorem exceptional_tower (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hne : action (q+1) P g ≠ 0) :
    ExceptionalTower q P := by
  intro e b hs
  have hq : 2 ≤ q := by
    by_contra hl
    exact hne (formal_upto_five hn (by omega) h hi)
  obtain ⟨i,hle,hi',ha,hx,hy⟩ := first_recovery hn (h.prefix (Nat.le_succ _)) hs hq
    (orientation_at_cut (PhaseFrac n) hn h hi hne hs)
  have hv := h.prefix (by omega : i+1 ≤ q+1)
  refine ⟨i,hle,hi',recovery_at hv hs ha hx hy,no_quadratic_recovery hv hs hx hy,?_⟩
  intro hl
  have ht := tower_layers hv hs (Nat.le_succ i) (fun j hj hj' => by
    rwa [show j = i by omega])
  have hsq := (scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
    hs.first (fun j => (hs.chart j).1)).square (h.unit 0 (Nat.zero_le _))
  have hx' : scale φ (P.u 0) e ∈ marked P b (i+1) := by
    rw [marked,pathField_complex_eq]
    have hm := imaginaryBase_mem (fracToAlg n) (phaseI n) hy
    rw [scale,map_inv₀] at hm
    exact hm
  have hz := ht.2 (marked P b i) (.refl _) _ (line_le_path hsq)
    ((le_sup_left : marked P b (i+1) ≤ marked P b (i+1) ⊔ marked P b i) hx')
  rw [marked,pathField_complex_eq] at hz
  apply hx
  apply imaginary_descent (fracToAlg n) (phaseI_sq n) (phase_real n)
  rw [scale,map_inv₀]
  exact hz

theorem formal_mixed_tower (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hs : Start P e b)
    (hl : ∀ i, 2 ≤ i → i < q → PlaneOrNonalgebraic (P.graph i) (P.p (i+1)) ∨
      QuadraticSection P b i ∨ TowerLayer P b i) :
    action (q+1) P g = 0 := by
  by_contra hne
  obtain ⟨i,hi',hi'',_,hq,ht⟩ := exceptional_tower hn h hi hne e b hs
  rcases hl i hi' hi'' with ha|he
  · apply ht
    rcases ha with ha|ha
    · exact .inl ((h.nonalgebraic_at (by omega : i < q+1)).mpr ha)
    · right
      left
      rw [marked,marked,pathField_complex_eq,pathField_complex_eq,
        plane_step_eq (PhaseFrac n) (h.prefix (by omega : i+1 ≤ q+1)) hs.first hs.chart hs.jac ha]
  · exact he.elim hq ht

end Formal

theorem theoremB_iff_exceptional_tower :
    TheoremB ↔ ∀ n, 1 ≤ n → ∀ q, 5 ≤ q → ∀ (P : Formal.Path n) g,
      RemainingPath q P g → ExceptionalTower q P → TwoSidedRecovery P q →
      (q = 5 → ∀ i < 6, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) →
      action (q+1) P g = 0 := by
  rw [theoremB_iff_two_sided]
  refine ⟨fun h n hn q hq P g hr ht => h n hn q hq P g hr (fun e b hs => ?_),?_⟩
  · obtain ⟨i,h1,h2,h3,_⟩ := ht e b hs
    exact ⟨i,h1,h2,h3⟩
  intro h n hn q hq P g hr _ hs ha
  by_contra hne
  exact hne (h n hn q hq P g hr (exceptional_tower hn hr.valid hr.closes hne) hs ha)

end Ivrii
