module

public import TwoTermWeylLawLean.FormHeat
public import TwoTermWeylLawLean.Upgrade58.RobinCompare
public import TwoTermWeylLawLean.Upgrade58.InfiniteHeat

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

open Real

def wallVector (hR : Realization Ω D U R) (j : ℕ) : SpaceY Ω :=
  traceY (hR.1 j).1.choose.1

def heatTerm (S : Spectrum d) (t : ℝ) (i : ℕ) := exp (-t * S.μ i)

/-- Compare an orthonormal family of weak Robin modes to the spectrum
of a second boundary form, with a mode-dependent gain. -/
theorem heat_gain (hΩ : Domain Ω) (ht : T.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    {w : ℕ → ℝ} (hw : ∀ j, let x := wallVector hR j
      ⟪x,T x⟫.re + w j ≤ ⟪x,U x⟫.re)
    {t : ℝ} (hp : 0 < t) (hz : Summable (heatTerm S t)) :
    Summable (fun j => exp (-t * (R.μ j - w j))) ∧
      (∑' j, exp (-t * (R.μ j - w j))) ≤ ∑' i, heatTerm S t i := by
  obtain ⟨G,hg⟩ := bounded_trace hΩ
  obtain ⟨a,A,ha,hA,hc⟩ := mixed_form hΩ hg D T ht
  have := mixed_complete hΩ G D
  let Q := wallMap G D
  let B := A + Q.adjoint.comp ((U-T).comp Q)
  have hb : MixedForm G D U a B := by
    intro x y
    change ⟪x,A y + Q.adjoint (U (Q y) - T (Q y))⟫ = _
    rw [inner_add_right,ContinuousLinearMap.adjoint_inner_right,inner_sub_right,ha]
    unfold Q
    ring
  let v := fun j => insertField hΩ hg (hR.1 j).1.choose
  have hv := hR.decomposition hΩ hg hb
  have hn (x) : 0 ≤ ⟪x,A x⟫.re := by nlinarith [hc x,sq_nonneg ‖x‖]
  refine (hS.decomposition hΩ hg ha).heat (b := fun j => R.μ j - w j)
    (v := v) hn hA hv.orth (fun j => ?_) hp hz
  have hdiag : ⟪v j,B (v j)⟫ = ((R.μ j+a:ℝ):ℂ) := by
    have h := hv.eigen j (v j)
    rw [inner_self_eq_norm_sq_to_K,hv.orth.1 j] at h
    simpa using h
  have hq : wallMap G D (v j) = wallVector hR j := hg.field hΩ (hR.1 j).1.choose.1
  have h' := congrArg Complex.re hdiag
  rw [hb,hq,Complex.add_re,Complex.add_re,Complex.ofReal_re] at h'
  rw [ha,hq,Complex.add_re,Complex.add_re]
  have hj := hw j
  dsimp only at hj
  linarith

theorem heat_order (hΩ : Domain Ω) (ht : T.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (hle : ∀ x, ⟪x,T x⟫.re ≤ ⟪x,U x⟫.re)
    {t : ℝ} (hp : 0 < t) (hz : Summable (heatTerm S t)) :
    Summable (heatTerm R t) ∧ (∑' j, heatTerm R t j) ≤ ∑' i, heatTerm S t i := by
  have h :=
    heat_gain hΩ ht hS hR (w := fun _ => 0) (fun j => by
      dsimp only; rw [add_zero]; exact hle _) hp hz
  simp only [sub_zero] at h
  exact h

/-- The boundary mass in (13.5) follows from the two smooth constant
heat traces alone. This also proves summability of the nonlocal heat
series and of its boundary-weighted exponential perturbation. -/
theorem robin_window (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (hS : Realization Ω D T S)
    {P M : Spectrum d} (hm : BasisFor Ω D (fun _ => -(‖T‖+1)) M)
    (hp : BasisFor Ω D (fun _ => ‖T‖) P) {r C : ℝ} (hr : 0 < r)
    (hh : let t := (r^2)⁻¹
          Summable (heatTerm M t) ∧
          (∑' j, heatTerm M t j) - (∑' j, heatTerm P t j) ≤ C * t ^ (1 - (d:ℝ)/2)) :
    ∑' j, (if S.μ j ≤ r^2 then ‖wallVector hS j‖^2 else 0) ≤ exp 1 * C * r^d := by
  let t := (r^2)⁻¹
  have ht' : 0 < t := by unfold t; positivity
  obtain ⟨hz,hd⟩ := hh
  have hM := (constantOp_iff hD _).mpr hm
  have hP := (constantOp_iff hD _).mpr hp
  have hb (x : SpaceY Ω) : |⟪x,T x⟫.re| ≤ ‖T‖ * ‖x‖^2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
  have hlow (x : SpaceY Ω) :
      ⟪x,constantOp Ω (-(‖T‖+1)) x⟫.re + ‖x‖^2 ≤ ⟪x,T x⟫.re := by
    rw [constantOp_diag]
    linarith [(abs_le.mp (hb x)).1]
  obtain ⟨hs, _⟩ := heat_order hΩ (constantOp_symm _ _) hM hS
    (fun x => (le_add_of_nonneg_right (sq_nonneg ‖x‖)).trans (hlow x)) ht' hz
  obtain ⟨_,hu⟩ := heat_order hΩ ht hS hP (fun x => by
    rw [constantOp_diag]; exact (abs_le.mp (hb x)).2) ht' hs
  obtain ⟨hs',hl⟩ := heat_gain hΩ (constantOp_symm _ _) hM hS
    (w := fun j => ‖wallVector hS j‖^2) (fun j => hlow _) ht' hz
  exact rough_mass_tsum (w := fun j => ‖wallVector hS j‖^2) hr hS.2.2.2
    (fun _ => sq_nonneg _) ⟨hs',hs,(sub_le_sub hl hu).trans hd⟩

end Weyl.Upgrade58.NonlocalRobinTraceNorm
