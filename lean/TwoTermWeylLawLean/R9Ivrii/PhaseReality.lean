module
public import TwoTermWeylLawLean.R9Ivrii.IndividualConstants
public import TwoTermWeylLawLean.R9Ivrii.ExtensionConstants
import Mathlib.Tactic.Linarith

/-! ## Reality of the phase field and its imaginary quadratic extension -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {L M : Type} [Field L] [Field M]

theorem phase_algebraic (n : ℕ) [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]
    {x : L} (hx : IsAlgebraic ℝ x) : x ∈ (algebraMap ℝ L).fieldRange := by
  let W := fun i : Vars n => (Pi.single i 1 : Weights n)
  have hw : TotalFrame W := by
    intro w
    refine ⟨w,fun f => ?_⟩
    simp [W,vary_apply,Pi.single_apply]
  let _ : IsDomain (R n) := NoZeroDivisors.to_isDomain _
  choose δ hd using fun i => fraction_variation L (vary (W i))
  have h : x ∈ stationary δ := by
    intro i
    apply algebraic_is_constant hx
    intro r
    rw [← phase_constants n L,hd,vary_const,map_zero]
  obtain ⟨r,hr⟩ := frame_constants hw hd h
  rw [phase_constants] at hr
  exact RingHom.mem_fieldRange.mpr ⟨r,hr.symm⟩

theorem phase_real (n : ℕ) [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L] (x : L) : x ^ 2 ≠ -1 := by
  intro he
  have hx : IsAlgebraic ℝ x := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [he]
    exact isAlgebraic_one.neg
  obtain ⟨r,rfl⟩ := RingHom.mem_fieldRange.mp (phase_algebraic n hx)
  have hh : r ^ 2 = -1 := by
    apply (algebraMap ℝ L).injective
    rw [map_pow,map_neg,map_one,he]
  nlinarith [sq_nonneg r]

def imaginaryBase (K : Subfield L) (f : L →+* M) (z : M) : Subfield M :=
  insertRoot (K.map f) z

theorem imaginary_outside (f : L →+* M) {z : M} (hz : z^2 = -1)
    (hr : ∀ x : L, x ^ 2 ≠ -1) (x : L) : f x ≠ z := by
  intro he
  apply hr x
  apply f.injective
  rw [map_pow,he,hz,map_neg,map_one]

theorem imaginary_stationary [CharZero M] {z : M} (hz : z^2 = -1)
    (d : Derivation ℤ M M) : d z = 0 := by
  have hn : z ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hz
    exact neg_ne_zero.mpr one_ne_zero hz.symm
  have h := congrArg d hz
  rw [sq,Derivation.leibniz,smul_eq_mul,← two_mul,map_neg,Derivation.map_one_eq_zero,neg_zero] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (two_ne_zero' M))).resolve_left hn

end Ivrii.Formal
