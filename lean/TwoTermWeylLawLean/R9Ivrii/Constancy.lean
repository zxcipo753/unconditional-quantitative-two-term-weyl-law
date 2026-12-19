module
public import TwoTermWeylLawLean.R9Ivrii.SeriesChain
import Mathlib.Tactic.Ring

/-! ## Stationarity for signed paths, including the closing segment (§18.2) -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {g : Motion n}

theorem series_two_ne : (2 : R n) ≠ 0 := by
  intro h
  have e := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at e
  exact two_ne_zero e

theorem normal_sq_ne (h : Valid q P) {i : ℕ} (hi : i < q) :
    let N := (P.graph i).normal (P.p (i+1))
    N ⬝ᵥ N ≠ 0 := by
  let N := (P.graph i).normal (P.p (i+1))
  have hu : P.u i ⬝ᵥ N ≠ 0 := by
    intro hz
    exact h.transverse i hi (hz ▸ map_zero constantCoeff)
  have hr : (N ⬝ᵥ N) • (P.u i - P.u (i+1)) = (2 * (P.u i ⬝ᵥ N)) • N :=
    h.reflection i hi
  change N ⬝ᵥ N ≠ 0
  intro hz
  rw [hz, zero_smul] at hr
  have hh := congrArg (fun v => P.u i ⬝ᵥ v) hr.symm
  rw [dotProduct_smul, smul_eq_mul, dotProduct_zero] at hh
  exact mul_ne_zero (mul_ne_zero series_two_ne hu) hu hh

theorem specular_variation (h : Valid q P) {i : ℕ} (hi : i < q) (j : Vars n) :
    P.u i ⬝ᵥ diff j (P.p (i+1)) = P.u (i+1) ⬝ᵥ diff j (P.p (i+1)) := by
  have eq := congrArg (fun v => v ⬝ᵥ diff j (P.p (i+1))) (h.reflection i hi)
  simp only [smul_dotProduct, smul_eq_mul, Graph.normal_diff (h.incidence i hi),
    mul_zero, sub_dotProduct] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (normal_sq_ne h hi))

theorem unit_variation {u : V n} (hu : u ⬝ᵥ u = 1) (j : Vars n) :
    u ⬝ᵥ diff j u = 0 := by
  have e := congrArg (pderiv j) hu
  simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul,
    Finset.sum_add_distrib, pderiv_one] at e
  exact (mul_eq_zero.mp ((two_mul _).trans e)).resolve_left series_two_ne

theorem flight_variation {u p p' : V n} {t : R n}
    (hu : u ⬝ᵥ u = 1) (hp : p' = p + t • u) (j : Vars n) :
    pderiv j t = u ⬝ᵥ diff j p' - u ⬝ᵥ diff j p := by
  have hv : diff j p' = diff j p + (t • diff j u + pderiv j t • u) := by
    funext i
    simp only [hp, diff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, Derivation.leibniz]
    rw [mul_comm (u i)]
  rw [hv, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    unit_variation hu, hu, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add, add_sub_cancel_left]

theorem variation_sum (h : Valid q P) (j : Vars n) :
    pderiv j (∑ i ∈ Finset.range q, P.travel i) =
      P.u q ⬝ᵥ diff j (P.p q) - P.u 0 ⬝ᵥ diff j (P.p 0) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, map_add, ih (h.prefix (Nat.le_succ _)),
      flight_variation (h.unit q (Nat.le_succ _)) (h.line q (Nat.lt_succ_self _)),
      specular_variation h (Nat.lt_succ_self q) j]
    ring

theorem motion_diff (g : Motion n) (p : V n) (j : Vars n) :
    diff j (g.rotate p + g.shift) = g.rotate (diff j p) := by
  funext i
  simp only [diff, Pi.add_apply, Motion.rotate, Motion.shift, Matrix.mulVec, dotProduct,
    Matrix.map_apply, map_add, map_sum, Derivation.leibniz, pderiv_C, smul_eq_mul,
    mul_zero, add_zero]

theorem action_partial_zero (h : Valid q P) (hi : IdentityOnLines q P g) (j : Vars n) :
    pderiv j (action q P g) = 0 := by
  obtain ⟨hu, s, hp⟩ := hi
  have he : P.u 0 ⬝ᵥ diff j (g.rotate (P.p q) + g.shift) =
      P.u q ⬝ᵥ diff j (P.p q) := by
    rw [motion_diff, ← hu, g.rotate_dot]
  rw [signed_action h hu hp, map_add, variation_sum h,
    flight_variation (h.unit 0 (Nat.zero_le _)) hp, he]
  ring

/-- For an identity of oriented lines the complete formal action is a
constant. The vanishing of this constant is a separate field-theoretic question. -/
theorem action_constant (h : Valid q P) (hi : IdentityOnLines q P g) :
    action q P g = C (constantCoeff (action q P g)) := by
  apply pderiv.ext
  · intro i
    rw [pderiv_C, action_partial_zero h hi]
  · simp

theorem action_zero_iff_center (h : Valid q P) (hi : IdentityOnLines q P g) :
    action q P g = 0 ↔ constantCoeff (action q P g) = 0 := by
  constructor
  · intro hz
    rw [hz, map_zero]
  · intro hz
    exact (action_constant h hi).trans (by rw [hz, map_zero])

end Ivrii.Formal
