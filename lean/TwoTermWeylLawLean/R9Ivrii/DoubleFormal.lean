module
public import TwoTermWeylLawLean.R9Ivrii.Differential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! ## Two arbitrary formal reflections and a final motion

Fix the first mark and vary the input direction. The squared position
variation of the second mark can be computed from either end. Nonzero
action would force equal signed distances to that mark, each constant.
Varying all incoming directions would then make the second hit normal,
and hence the first hit normal for a full family of rays. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal
variable {n : ℕ} {P : Path n} {g : Motion n}

theorem varied_segment_sq {u : V n} (hu : u ⬝ᵥ u = 1) (w : Weights n) (t : R n) :
    variation w (t • u) ⬝ᵥ variation w (t • u) =
      t ^ 2 * (variation w u ⬝ᵥ variation w u) + (vary w t) ^ 2 := by
  rw [variation_smul]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hu, dotProduct_comm (variation w u) u, variation_unit hu]
  ring

theorem two_close (h : Valid 2 P) (hi : IdentityOnLines 2 P g) :
    P.p 1 = g.rotate (P.p 2) + g.shift + (action 2 P g - P.travel 1) • P.u 0 := by
  obtain ⟨s, hs⟩ := hi.2
  have ha : action 2 P g - P.travel 1 = s + P.travel 0 := by
    rw [signed_action h hi.1 hs, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  calc
    _ = P.p 0 + P.travel 0 • P.u 0 := h.line 0 (by decide)
    _ = _ := by rw [hs, ha, add_smul, add_assoc]

theorem second_variation (h : Valid 2 P) (hi : IdentityOnLines 2 P g)
    {w : Weights n} (hw : variation w (P.p 1) = 0) :
    g.rotate (variation w (P.travel 1 • P.u 1)) +
      variation w ((action 2 P g - P.travel 1) • P.u 0) = 0 := by
  have he := congrArg (variation w) (two_close h hi)
  have hp : P.p 2 = P.p 1 + P.travel 1 • P.u 1 := h.line 1 (by decide)
  rw [variation_add, variation_add, variation_rotate, hp, variation_add, hw,
    zero_add, variation_shift, add_zero] at he
  exact he.symm

theorem two_equal_distances (hn : 1 ≤ n) (h : Valid 2 P) (hi : IdentityOnLines 2 P g)
    (ha : action 2 P g ≠ 0) : action 2 P g = 2 * P.travel 1 := by
  obtain ⟨w, hw, hne⟩ := pencil_nondegenerate hn h (by decide)
  have he := eq_neg_of_add_eq_zero_left (second_variation h hi hw)
  have hs := congrArg (fun v => v ⬝ᵥ v) he
  simp only [Motion.rotate_dot, neg_dotProduct, dotProduct_neg, neg_neg] at hs
  rw [varied_segment_sq (h.unit 1 (by decide)), varied_segment_sq (h.unit 0 (by decide)),
    map_sub, vary_action h hi, zero_sub, neg_sq, ← variation_reflect h (i := 0) (by decide) hw]
    at hs
  have ht := mul_right_cancel₀ hne (add_right_cancel hs)
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show action 2 P g * (action 2 P g - 2 * P.travel 1) = 0 from ?_)).resolve_left ha
  linear_combination -ht

theorem two_pencil (h : Valid 2 P) (hi : IdentityOnLines 2 P g)
    (ha : action 2 P g ≠ 0) (he : action 2 P g = 2 * P.travel 1)
    {w : Weights n} (hw : variation w (P.p 1) = 0) :
    g.rotate (variation w (P.u 1)) + variation w (P.u 0) = 0 := by
  have ht : P.travel 1 ≠ 0 := fun hz => ha (by rw [he, hz, mul_zero])
  have hd : vary w (P.travel 1) = 0 := by
    have e := vary_action h hi w
    rw [he, two_mul, map_add, ← two_mul] at e
    exact (mul_eq_zero.mp e).resolve_left series_two_ne
  have eq := second_variation h hi hw
  rw [he, two_mul, add_sub_cancel_right, variation_smul, variation_smul, hd, zero_smul,
    zero_smul, add_zero, add_zero, g.rotate_smul, ← smul_add] at eq
  exact (smul_eq_zero.mp eq).resolve_left ht

theorem second_parallel (h : Valid 2 P) (hi : IdentityOnLines 2 P g)
    (ha : action 2 P g ≠ 0) (he : action 2 P g = 2 * P.travel 1) :
    ∃ c : R n, g.rotate (P.u 1) = c • P.u 0 := by
  let V₁ := g.rotate (P.u 1)
  refine ⟨V₁ ⬝ᵥ P.u 0, ?_⟩
  funext i
  let Y : V n := Pi.single i 1 - P.u 0 i • P.u 0
  have hy : P.u 0 ⬝ᵥ Y = 0 := by
    dsimp only [Y]
    rw [dotProduct_sub, dotProduct_single_one, dotProduct_smul, h.unit 0 (by decide),
      smul_eq_mul, mul_one, sub_self]
  obtain ⟨w, hw, hu⟩ := first_lift h (by decide) (X := 0) (dotProduct_zero _) hy
  have ht := two_pencil h hi ha he hw
  have hz := congrArg (fun v => V₁ ⬝ᵥ v) ht
  change V₁ ⬝ᵥ (g.rotate _ + _) = V₁ ⬝ᵥ 0 at hz
  rw [dotProduct_add, dotProduct_zero, show V₁ = g.rotate (P.u 1) from rfl, g.rotate_dot,
    variation_unit (h.unit 1 (by decide)), zero_add, hu] at hz
  dsimp only [Y] at hz
  rw [dotProduct_sub, dotProduct_single_one, dotProduct_smul, smul_eq_mul, mul_comm (P.u 0 i)]
    at hz
  exact sub_eq_zero.mp hz

theorem second_stationary (h : Valid 2 P) (hi : IdentityOnLines 2 P g)
    (ha : action 2 P g ≠ 0) (he : action 2 P g = 2 * P.travel 1) (w : Weights n) :
    P.u 1 ⬝ᵥ variation w (P.p 2) = 0 := by
  obtain ⟨c, hc⟩ := second_parallel h hi ha he
  have hp (v : V n) : P.u 1 ⬝ᵥ v = c * (P.u 2 ⬝ᵥ v) := by
    rw [← g.rotate_dot (P.u 1) v, hc, ← hi.1, smul_dotProduct, g.rotate_dot, smul_eq_mul]
  let N := (P.graph 1).normal (P.p 2)
  have hc1 : c ≠ 1 := by
    intro h1
    have hv := hp N
    rw [h1, one_mul] at hv
    have ht : P.u 1 ⬝ᵥ N + P.u 2 ⬝ᵥ N = 0 :=
      reflection_pair (normal_sq_ne h (i := 1) (by decide)) (h.reflection 1 (by decide))
    rw [← hv, ← two_mul] at ht
    have hz := (mul_eq_zero.mp ht).resolve_left series_two_ne
    exact h.transverse 1 (by decide) (hz ▸ map_zero constantCoeff)
  have hv := hp (variation w (P.p 2))
  have ht : P.u 1 ⬝ᵥ variation w (P.p 2) = P.u 2 ⬝ᵥ variation w (P.p 2) :=
    tangential_components h (i := 1) (by decide) w
  rw [← ht] at hv
  by_contra hn
  exact hc1 (mul_right_cancel₀ hn (hv.symm.trans (one_mul _).symm))

theorem formal_two (hn : 1 ≤ n) (h : Valid 2 P) (hi : IdentityOnLines 2 P g) :
    action 2 P g = 0 := by
  by_contra ha
  have he := two_equal_distances hn h hi ha
  apply first_not_everywhere_normal hn h (by decide)
  intro w
  have hd := vary_action h hi w
  rw [he, two_mul, map_add, ← two_mul] at hd
  have hz := (mul_eq_zero.mp hd).resolve_left series_two_ne
  have hs := second_stationary h hi ha he w
  have hp : P.p 2 = P.p 1 + P.travel 1 • P.u 1 := h.line 1 (by decide)
  rw [hp, variation_add, variation_smul, hz, zero_smul, add_zero, dotProduct_add,
    dotProduct_smul, variation_unit (h.unit 1 (by decide)), smul_zero, add_zero] at hs
  exact (tangential_components h (i := 0) (by decide) w).trans hs

theorem formal_upto_two (hn : 1 ≤ n) {q : ℕ} (hq : q ≤ 2) (h : Valid q P)
    (hi : IdentityOnLines q P g) : action q P g = 0 := by
  rcases (show q ≤ 1 ∨ q = 2 by omega) with hq' | rfl
  · exact formal_upto_one hn hq' h hi
  · exact formal_two hn h hi

end Ivrii.Formal
