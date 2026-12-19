module
public import TwoTermWeylLawLean.R9Ivrii.ShortFormal
import Mathlib.Tactic.Ring

/-! ## Independent transverse motions at a marked contact

Every tangent variation of the mark and every orthogonal variation of
the incoming direction are simultaneously realizable. This is over the
formal series ring, before taking any field of fractions. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal
variable {n q : ℕ} {P : Path n} {u p : V n} {G : Graph n}

theorem variation_unit (hu : u ⬝ᵥ u = 1) (w : Weights n) : u ⬝ᵥ variation w u = 0 := by
  rw [variation_sum_diff, dotProduct_sum]
  simp only [dotProduct_smul, unit_variation hu, smul_zero, Finset.sum_const_zero]

theorem parallel_zero {A u v : V n} {a : R n} (ha : a ≠ 0) (h : A ⬝ᵥ u ≠ 0)
    (hv : A ⬝ᵥ v = 0) {b : R n} (he : a • v = b • u) : v = 0 := by
  have eq := congrArg (fun y => A ⬝ᵥ y) he
  simp only [dotProduct_smul, smul_eq_mul, hv, mul_zero] at eq
  rw [(mul_eq_zero.mp eq.symm).resolve_right h, zero_smul] at he
  exact (smul_eq_zero.mp he).resolve_left ha

theorem lift_motion (h : Full p u) (hu : u ⬝ᵥ u = 1) (hg : G.Incident p)
    (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    {X Y : V n} (hx : G.normal p ⬝ᵥ X = 0) (hy : u ⬝ᵥ Y = 0) :
    ∃ w, variation w p = X ∧ variation w u = Y := by
  obtain ⟨e, c, hb, hc, hd⟩ := h
  let k := e none
  have hk : u k ≠ 0 := fun hz => hb (by rw [show u (e none) = 0 from hz, map_zero])
  let da (i : Fin n) := (Y (e (some i)) - c (.inl i) * Y k) * (u k)⁻¹
  let db (i : Fin n) := X (e (some i)) - c (.inl i) * X k - da i * p k
  obtain ⟨w, hw⟩ := prescribe c hd (Sum.elim da db)
  have ha (i : Fin n) : vary w (c (.inl i)) * u k = Y (e (some i)) - c (.inl i) * Y k := by
    rw [show vary w (c (.inl i)) = da i from hw _, show da i = _ * (u k)⁻¹ from rfl,
      mul_assoc, MvPowerSeries.inv_mul_cancel _ hb, mul_one]
  have hp (i : Fin n) : vary w (c (.inr i)) =
      X (e (some i)) - c (.inl i) * X k - vary w (c (.inl i)) * p k := by
    rw [show vary w (c (.inl i)) = da i from hw _]
    exact hw _
  have hp' (i : Fin n) : p (e (some i)) = c (.inr i) + c (.inl i) * p k := (hc i).2
  have hu' (i : Fin n) : u (e (some i)) = c (.inl i) * u k := (hc i).1
  have hn : G.normal p ⬝ᵥ u ≠ 0 := by
    rw [dotProduct_comm]
    exact fun hz => ht (by rw [hz, map_zero])
  refine ⟨w, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
  · refine parallel_zero hk hn (by rw [dotProduct_sub, variation_tangent hg, hx, sub_zero])
      (b := vary w (p k) - X k) ?_
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    cases i with
    | none => exact mul_comm _ _
    | some i =>
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, variation, hp', hu', map_add,
        Derivation.leibniz, hp]
      ring
  · refine parallel_zero hk (hu.trans_ne one_ne_zero)
      (by rw [dotProduct_sub, variation_unit hu, hy, sub_zero]) (b := vary w (u k) - Y k) ?_
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    cases i with
    | none => exact mul_comm _ _
    | some i =>
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, variation, hu', Derivation.leibniz]
      rw [mul_comm (u k) (vary w (c (.inl i))), ha]
      ring

theorem first_lift (h : Valid q P) (hq : 0 < q) {X Y : V n}
    (hx : (P.graph 0).normal (P.p 1) ⬝ᵥ X = 0) (hy : P.u 0 ⬝ᵥ Y = 0) :
    ∃ w, variation w (P.p 1) = X ∧ variation w (P.u 0) = Y := by
  have hf : Full (P.p 1) (P.u 0) := by
    rw [h.line 0 hq]
    exact h.full.shift _
  exact lift_motion hf (h.unit 0 (Nat.zero_le _)) (h.incidence 0 hq)
    (h.transverse 0 hq) hx hy

theorem vary_subst_fixed {a : Fin n → R n} (ha : HasSubst a) {w : Weights n}
    (hz : ∀ i, vary w (a i) = 0) (f : MvPowerSeries (Fin n) ℝ) :
    vary w (subst a f) = 0 := by
  rw [vary_apply]
  simp_rw [subst_partial ha, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  calc
    _ = subst a (pderiv i f) * vary w (a i) := by
      rw [vary_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = 0 := by rw [hz, mul_zero]

theorem variation_normal_fixed (h : G.Incident p) {w : Weights n} (hz : variation w p = 0) :
    variation w (G.normal p) = 0 := by
  funext i
  change vary w (G.normal p i) = 0
  unfold Graph.normal
  cases G.axes.symm i with
  | none => exact Derivation.map_one_eq_zero _
  | some k =>
    rw [map_neg, vary_subst_fixed (Graph.admissible h) ?_, neg_zero]
    intro j
    rw [Graph.arg, map_sub, vary_const, sub_zero]
    exact congrFun hz _

end Ivrii.Formal
