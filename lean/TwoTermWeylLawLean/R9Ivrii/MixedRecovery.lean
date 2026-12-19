module
public import TwoTermWeylLawLean.R9Ivrii.FirstRecovery
public import TwoTermWeylLawLean.R9Ivrii.TowerFork
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.PeriodFive

/-! # Necessary subextensions for a nonzero action at every length -/
@[expose] public section
noncomputable section
namespace Ivrii
open Formal
namespace Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a : Axes n} {b c : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

def RecoveryAt (P : Path n) (b : Vars n → R n) (q : ℕ) : Prop :=
  ∃ (a : Axes n) (c : Vars n → R n) (F : MvPolynomial (Axis n) ℝ) (δ : PhaseAlg n),
    Start (P.suffix q) a c ∧ MvPolynomial.aeval (P.graph q).plot F = 0 ∧
    Irreducible (complexifyPoly (Axis n) F) ∧ 2 ≤ F.totalDegree ∧
    let K := (lineField ℂ φ c).toSubfield
    let E := (pathField ℂ φ b q P).toSubfield
    let N := (sectionClosure a (phaseEmb n ∘ c) (complexifyPoly (Axis n) F)).toSubfield
    let z := scale φ (P.u q) a
    SymSplit K (pathField ℂ φ c 1 (P.suffix q)).toSubfield N F.totalDegree δ ∧
    z ∉ E ∧ TowerFork K E N F.totalDegree δ z

theorem recovery_at (h : Valid (q+1) P) (hs : Start P e b)
    (ha : ¬ PlaneOrNonalgebraic (P.graph q) (P.p (q+1)))
    (hx : scale ι (P.u 0) e ∉ cut (PhaseFrac n) b P q)
    (hy : scale ι (P.u 0) e ∈ cut (PhaseFrac n) b P (q+1)) : RecoveryAt P b q := by
  obtain ⟨a,c,he,hc,hj⟩ := h.full_at q (Nat.le_succ _)
  have ht : Start (P.suffix q) a c := ⟨he,hc,hj⟩
  have hv := h.suffix (le_refl (q+1))
  obtain ⟨F,hz,hir,hd,_⟩ := hv.contact_equation ha
  obtain ⟨δ,s⟩ := hv.symmetric_contact ht hz hir hd
  obtain ⟨ho,hw⟩ := recovery_shift h hs ht hx hy
  refine ⟨a,c,F,δ,ht,hz,hir,hd,s,ho,s.recovery_fork ?_ ?_ ?_ ho hw⟩
  · rw [lineField_complex_eq,pathField_complex_eq]
    exact complexifySubfield_mono n (ray_field_le_prefix (PhaseFrac n) h hs.first hs.chart hs.jac
      ht.first (incident_shift_coordinates h (a := a) (b := c) ht.chart) ht.jac)
  · exact (scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
      ht.first (fun i => (ht.chart i).1)).square (hv.unit 0 (Nat.zero_le _))
  · obtain ⟨_,⟨w⟩⟩ := hv.section_tangent ht hz hir hd
    have hi' : AlgebraicIndependent ℂ (phaseEmb n ∘ c) :=
      ((independent_of_jacobian ht.jac).map' (phaseEmb_injective n)).extendScalars ℂ
    have hroot := (hv.incidence 0 Nat.one_pos).section_root
      (fun j => (incident_shift_coordinates hv ht.chart j).2) hz
    exact w.no_direction hi' hir hd hroot
      (scale_square («ι» := φ) (phaseEmb_injective n)
        ht.first (fun i => (ht.chart i).1) (hv.unit 0 (Nat.zero_le _)))

def MixedObstruction (q : ℕ) (P : Path n) : Prop :=
  ∀ (e : Axes n) (b : Vars n → R n), Start P e b → ∃ i, 2 ≤ i ∧ i < q ∧ RecoveryAt P b i

theorem tower_obstruction (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hne : action (q+1) P g ≠ 0) :
    MixedObstruction q P := by
  intro e b hs
  have hq : 2 ≤ q := by
    by_contra hl
    exact hne (formal_upto_five hn (by omega) h hi)
  obtain ⟨i,hi',hiq,ha,hx,hy⟩ := first_recovery hn (h.prefix (Nat.le_succ _)) hs hq
    (orientation_at_cut (PhaseFrac n) hn h hi hne hs)
  exact ⟨i,hi',hiq,recovery_at (h.prefix (by omega : i+1 ≤ q+1)) hs ha hx hy⟩
end Formal

theorem theoremB_iff_tower_obstruction :
    TheoremB ↔ ∀ n, 1 ≤ n → ∀ q, 5 ≤ q → ∀ (P : Formal.Path n) g,
      RemainingPath q P g → MixedObstruction q P → action (q+1) P g = 0 := by
  rw [theoremB_iff_from_six]
  refine ⟨fun h n hn q hq P g hr _ => h n hn q hq P g hr,?_⟩
  intro h n hn q hq P g hr
  by_contra hne
  exact hne (h n hn q hq P g hr (tower_obstruction hn hr.valid hr.closes hne))

end Ivrii
