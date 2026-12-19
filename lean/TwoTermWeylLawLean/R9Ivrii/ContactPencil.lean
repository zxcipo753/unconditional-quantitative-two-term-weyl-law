module
public import TwoTermWeylLawLean.R9Ivrii.LieVariation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! ## Angular motion in the plane of an incoming and reflected pair

At a fixed contact the normal is stationary. Varying the incoming
direction towards the outgoing direction therefore varies the latter
towards the former. Both angle factors are nonzero as formal series,
even when the central contact is normal. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {u v N : V n}

theorem fixed_reflection (h : Valid q P) (hq : 0 < q) {w : Weights n}
    (hw : variation w (P.p 1) = 0) :
    let N := (P.graph 0).normal (P.p 1)
    (N ⬝ᵥ N) • (variation w (P.u 0) - variation w (P.u 1)) =
      (2 * (variation w (P.u 0) ⬝ᵥ N)) • N := by
  have hn := variation_normal_fixed (h.incidence 0 hq) hw
  have he := congrArg (variation w) (h.reflection 0 hq)
  simp only [variation_smul,variation_sub,vary_dot,hn,dotProduct_zero,add_zero,
    zero_add,Derivation.leibniz,vary_two,smul_zero,zero_smul,smul_eq_mul,mul_zero] at he
  dsimp only
  rw [dotProduct_comm (variation w _)]
  exact he

theorem fixed_pairing (h : Valid q P) (hq : 0 < q) {w : Weights n}
    (hw : variation w (P.p 1) = 0) :
    P.u 0 ⬝ᵥ variation w (P.u 1) = P.u 1 ⬝ᵥ variation w (P.u 0) := by
  have ha := congrArg (fun t => t ⬝ᵥ variation w (P.u 0)) (h.reflection 0 hq)
  have hb := congrArg (fun t => P.u 0 ⬝ᵥ t) (fixed_reflection h hq hw)
  simp only [smul_dotProduct,sub_dotProduct,smul_eq_mul] at ha
  simp only [dotProduct_smul,dotProduct_sub,smul_eq_mul,
    dotProduct_comm (variation w (P.u 0)) _] at hb
  apply mul_left_cancel₀ (normal_sq_ne h hq)
  linear_combination ha - hb

theorem first_angle_ne (hn : 1 ≤ n) (h : Valid q P) (hq : 0 < q) :
    1 - P.u 0 ⬝ᵥ P.u 1 ≠ 0 ∧ 1 + P.u 0 ⬝ᵥ P.u 1 ≠ 0 := by
  let N := (P.graph 0).normal (P.p 1)
  have hN : P.u 0 ⬝ᵥ N ≠ 0 := fun hz => h.transverse 0 hq (hz ▸ map_zero constantCoeff)
  constructor
  · intro he
    have ha := congrArg (fun t => P.u 0 ⬝ᵥ t) (h.reflection 0 hq)
    simp only [dotProduct_smul,smul_eq_mul,dotProduct_sub,h.unit 0 (Nat.zero_le _),
      he,mul_zero] at ha
    exact mul_ne_zero (mul_ne_zero series_two_ne hN) hN ha.symm
  · intro he
    have ht := eq_neg_of_add_eq_zero_right he
    have hv : P.u 1 = -P.u 0 := by
      funext i
      let Y := (Pi.single i 1 : V n) - P.u 0 i • P.u 0
      have hy : P.u 0 ⬝ᵥ Y = 0 := by
        rw [show Y = _ - _ from rfl,dotProduct_sub,dotProduct_single_one,
          dotProduct_smul,smul_eq_mul,h.unit 0 (Nat.zero_le _),mul_one,sub_self]
      obtain ⟨w,hw,hw'⟩ := first_lift h hq (X := 0) (dotProduct_zero _) hy
      have hd := congrArg (vary w) he
      rw [map_add,Derivation.map_one_eq_zero,vary_dot,fixed_pairing h hq hw,
        zero_add,← two_mul,map_zero] at hd
      have hz := (mul_eq_zero.mp hd).resolve_left series_two_ne
      rw [hw',show Y = _ - _ from rfl,dotProduct_sub,dotProduct_single_one,dotProduct_smul,
        smul_eq_mul,dotProduct_comm (P.u 1),ht,mul_neg,mul_one] at hz
      exact sub_eq_zero.mp hz
    apply first_not_everywhere_normal hn h hq
    intro w
    have hd := tangential_components h hq w
    rw [show P.u (0+1) = -P.u 0 from hv,neg_dotProduct] at hd
    exact (mul_eq_zero.mp ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp hd))).resolve_left
      series_two_ne

theorem angular_lift (h : Valid q P) (hq : 0 < q) :
    ∃ w, variation w (P.p 1) = 0 ∧
      variation w (P.u 0) = P.u 1 - (P.u 0 ⬝ᵥ P.u 1) • P.u 0 ∧
      variation w (P.u 1) = P.u 0 - (P.u 0 ⬝ᵥ P.u 1) • P.u 1 := by
  let N := (P.graph 0).normal (P.p 1)
  let t := P.u 0 ⬝ᵥ P.u 1
  have hy : P.u 0 ⬝ᵥ (P.u 1 - t • P.u 0) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,h.unit 0 (Nat.zero_le _),mul_one,sub_self]
  obtain ⟨w,hw,hw'⟩ := first_lift h hq (X := 0) (dotProduct_zero _) hy
  refine ⟨w,hw,hw',?_⟩
  have hr := h.reflection 0 hq
  have hv := fixed_reflection h hq hw
  have hp : P.u 1 ⬝ᵥ N = -(P.u 0 ⬝ᵥ N) :=
    eq_neg_of_add_eq_zero_right (reflection_pair (normal_sq_ne h hq) hr)
  change (N ⬝ᵥ N) • (variation w (P.u 0) - variation w (P.u 1)) =
    (2 * (variation w (P.u 0) ⬝ᵥ N)) • N at hv
  rw [hw',sub_dotProduct,smul_dotProduct,smul_eq_mul,hp] at hv
  funext j
  have ha := congrFun hr j
  have hb := congrFun hv j
  change (N ⬝ᵥ N) * (P.u 0 j - P.u 1 j) = 2 * (P.u 0 ⬝ᵥ N) * N j at ha
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at hb ⊢
  apply mul_left_cancel₀ (show N ⬝ᵥ N ≠ 0 from normal_sq_ne h hq)
  change _ = (N ⬝ᵥ N) * (P.u 0 j - t * P.u 1 j)
  linear_combination -hb - (1+t) * ha

end Ivrii.Formal
