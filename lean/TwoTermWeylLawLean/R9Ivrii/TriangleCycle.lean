module
public import TwoTermWeylLawLean.R9Ivrii.AngularDifferentials
import Mathlib.Tactic.LinearCombination

/-! ## A closed three-reflection path cannot have positive action

First differentiate the skew identity and subtract the equation for
the commutator. This gives a normal derivative identity independent
of the side parameters. Differentiating that identity once more in
the pencil forces every motion of the first mark to be orthogonal
to the incoming ray, impossible by fullness.

This argument excludes a full formal cyclic identity. It does not
estimate the least order at which a smooth orbit is detected. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {u v A : V n} {a b L : R n} {r : Weights n}

theorem TriangleData.normal_equation (h : TriangleData u v A L a b)
    (hr : AngleFlow u v A a b r) (w : Weights n) :
    L * pairingDiff (u+v) (u-v) w = (1-u ⬝ᵥ v)^2 * pairingDiff (u+v) A w := by
  have hd := congrArg (vary r) (h.skew w)
  simp only [Derivation.leibniz,smul_eq_mul,h.stationary,map_add,vary_two,hr.factor,
    hr.skew,hr.point,hr.normal h.left h.right,mul_zero,add_zero] at hd
  apply mul_left_cancel₀ (mul_ne_zero (series_two_ne (n := n)) series_two_ne)
  linear_combination 2*(1-u ⬝ᵥ v) * h.skew w + h.skew (commWeights r w) - hd

theorem TriangleData.pairing_zero (h : TriangleData u v A L a b)
    (hr : AngleFlow u v A a b r) (hm : 1 - u ⬝ᵥ v ≠ 0) (hs : 1 + u ⬝ᵥ v ≠ 0)
    (w : Weights n) : pairingDiff (u+v) A w = 0 := by
  have he := h.normal_equation hr
  have hd := congrArg (vary r) (he w)
  simp only [pow_two,Derivation.leibniz,smul_eq_mul,h.stationary,hr.point,
    hr.normal h.left h.right,map_sub,Derivation.map_one_eq_zero,hr.angle,mul_zero,
    add_zero,zero_sub] at hd
  have h3 : (3 : R n) ≠ 0 := by
    intro hz
    have he' := congrArg constantCoeff hz
    rw [map_ofNat,map_zero] at he'
    norm_num at he'
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h3 hs) (pow_ne_zero 2 hm))
  linear_combination hd - he (commWeights r w) - ((1-u ⬝ᵥ v)-(1+u ⬝ᵥ v)) * he w

theorem triangle_perimeter_zero (hn : 1 ≤ n) {P : Path n} (h : Valid 3 P)
    (hu : P.u 3 = P.u 0) (hp : P.p 3 = P.p 0)
    (hx : constantCoeff (P.travel 1) ≠ 0) (hz : constantCoeff (P.travel 0) ≠ 0) :
    perimeter P = 0 := by
  by_contra hl
  obtain ⟨a,b,ht⟩ := triangle_data h hu hp hl hx hz
  obtain ⟨hm,hs⟩ := first_angle_ne hn h (by decide)
  obtain ⟨r,hA,hr,hr'⟩ := angular_lift h (by decide)
  have hf := ht.angular hs hA hr hr'
  apply first_not_everywhere_normal hn h (by decide)
  intro w
  have he := ht.pairing_zero hf hm hs w
  have he' : P.u 0 ⬝ᵥ variation w (P.p 1) = P.u 1 ⬝ᵥ variation w (P.p 1) :=
    tangential_components h (i := 0) (by decide) w
  rw [pairingDiff,add_dotProduct,← he',← two_mul] at he
  exact (mul_eq_zero.mp he).resolve_left series_two_ne

theorem no_positive_triangle (hn : 1 ≤ n) {P : Path n} (h : Valid 3 P)
    (hu : P.u 3 = P.u 0) (hp : P.p 3 = P.p 0)
    (ht : ∀ i < 3, 0 < constantCoeff (P.travel i)) : False := by
  have he := triangle_perimeter_zero hn h hu hp (ht 1 (by decide)).ne' (ht 0 (by decide)).ne'
  have hh := congrArg constantCoeff he
  rw [perimeter,map_add,map_add,map_zero] at hh
  exact (add_pos (add_pos (ht 1 (by decide)) (ht 2 (by decide))) (ht 0 (by decide))).ne' hh

end Ivrii.Formal
