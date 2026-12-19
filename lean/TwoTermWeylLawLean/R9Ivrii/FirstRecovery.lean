module
public import TwoTermWeylLawLean.R9Ivrii.PeriodFiveWord
public import TwoTermWeylLawLean.R9Ivrii.SeparatedWord

/-! # The step that first recovers direction on an arbitrary path -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a : Axes n} {b c : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

theorem first_recovery (hn : 1 ≤ n) (h : Valid q P) (hs : Start P e b) (hq : 2 ≤ q)
    (hx : scale ι (P.u 0) e ∈ cut (PhaseFrac n) b P q) :
    ∃ i, 2 ≤ i ∧ i < q ∧ ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)) ∧
      scale ι (P.u 0) e ∉ cut (PhaseFrac n) b P i ∧
      scale ι (P.u 0) e ∈ cut (PhaseFrac n) b P (i+1) := by
  induction q, hq using Nat.le_induction with
  | base => exact False.elim (two_marks_nonsquare (PhaseFrac n) hn h hs.first hs.chart hs.jac hx)
  | succ i hi ih =>
    by_cases hy : scale ι (P.u 0) e ∈ cut (PhaseFrac n) b P i
    · obtain ⟨j,hj,hji,hj'⟩ := ih (h.prefix (Nat.le_succ _)) hy
      exact ⟨j,hj,by omega,hj'⟩
    refine ⟨i,hi,Nat.lt_succ_self _,?_,hy,hx⟩
    intro ha
    apply hy
    apply strip_nonalgebraic_orientation (PhaseFrac n) h hs.first hs.chart hs.jac (Nat.le_succ _) _ hx
    intro j hj hj'
    rwa [show j = i by omega]

theorem recovery_shift (h : Valid (q+1) P) (hs : Start P e b) (ht : Start (P.suffix q) a c)
    (hx : scale ι (P.u 0) e ∉ cut (PhaseFrac n) b P q)
    (hy : scale ι (P.u 0) e ∈ cut (PhaseFrac n) b P (q+1)) :
    scale φ (P.u q) a ∉ (pathField ℂ φ b q P).toSubfield ∧
    scale φ (P.u q) a ∈ (pathField ℂ φ c 1 (P.suffix q)).toSubfield ⊔
      (pathField ℂ φ b q P).toSubfield := by
  constructor
  · rw [pathField_complex_eq]
    intro hz
    have hu : scale ι (P.u q) a ∈ cut (PhaseFrac n) b P q := by
      apply imaginary_descent (fracToAlg n) (phaseI_sq n) (phase_real n)
      rw [scale,map_inv₀]
      exact hz
    have he : scale ι (P.u q) a * ι (P.u q (a none)) = 1 :=
      (scale_components (IsFractionRing.injective _ _) ht.first (fun i => (ht.chart i).1)).1
    have hv := (cut (PhaseFrac n) b P q).mul_mem hu
      ((hs.at_cut (PhaseFrac n) (h.prefix (Nat.le_succ _))).2 (a none))
    rw [mul_left_comm,he,mul_one] at hv
    exact hx hv
  · have hz : scale φ (P.u q) a ∈ (pathField ℂ φ b (q+1) P).toSubfield := by
      rw [pathField_complex_eq]
      have hm := imaginaryBase_mem (fracToAlg n) (phaseI n)
        (scale_at_earlier_cut (PhaseFrac n) hs h (Nat.le_succ _) hy a)
      rw [scale,map_inv₀] at hm
      exact hm
    rw [pathField_split_C n h (Nat.le_succ _) hs.first hs.chart ht.first ht.chart,
      Nat.add_sub_cancel_left,sup_comm] at hz
    exact hz

end Ivrii.Formal
