module
public import TwoTermWeylLawLean.R9Ivrii.Lift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! ## Specular differential at a fixed mark -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal
variable {n q : ℕ} {P : Path n} {u v N : V n}

theorem reflection_pair (hn : N ⬝ᵥ N ≠ 0)
    (he : (N ⬝ᵥ N) • (u - v) = (2 * (u ⬝ᵥ N)) • N) :
    u ⬝ᵥ N + v ⬝ᵥ N = 0 := by
  have h := congrArg (fun x => x ⬝ᵥ N) he
  simp only [smul_dotProduct, sub_dotProduct, smul_eq_mul] at h
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  linear_combination -h

theorem reflection_norm (hn : N ⬝ᵥ N ≠ 0)
    (he : (N ⬝ᵥ N) • (u - v) = (2 * (u ⬝ᵥ N)) • N) :
    u ⬝ᵥ u = v ⬝ᵥ v := by
  have hp := reflection_pair hn he
  have h := congrArg (fun x => x ⬝ᵥ (u + v)) he
  simp only [smul_dotProduct, smul_eq_mul, sub_dotProduct, dotProduct_add] at h
  rw [dotProduct_comm N u, dotProduct_comm N v, ← mul_add (2 * (u ⬝ᵥ N)), hp, mul_zero, dotProduct_comm u v] at h
  apply mul_left_cancel₀ hn
  linear_combination h

theorem variation_sub (w : Weights n) (x y : V n) :
    variation w (x - y) = variation w x - variation w y := by
  funext i
  exact map_sub _ _ _

theorem vary_dot (w : Weights n) (x y : V n) :
    vary w (x ⬝ᵥ y) = x ⬝ᵥ variation w y + y ⬝ᵥ variation w x := by
  simp only [dotProduct, variation, map_sum, Derivation.leibniz, smul_eq_mul,
    Finset.sum_add_distrib]

theorem variation_reflect (h : Valid q P) {i : ℕ} (hi : i < q) {w : Weights n}
    (hp : variation w (P.p (i+1)) = 0) :
    variation w (P.u i) ⬝ᵥ variation w (P.u i) =
    variation w (P.u (i+1)) ⬝ᵥ variation w (P.u (i+1)) := by
  have hn := variation_normal_fixed (h.incidence i hi) hp
  have h2 : vary w 2 = 0 := by
    rw [← one_add_one_eq_two, map_add, Derivation.map_one_eq_zero, add_zero]
  have he := congrArg (variation w) (h.reflection i hi)
  simp only [variation_smul, variation_sub, vary_dot, hn, dotProduct_zero, add_zero,
    zero_add, Derivation.leibniz, h2, smul_zero, zero_smul, smul_eq_mul, mul_zero] at he
  apply reflection_norm (normal_sq_ne h hi)
  rw [dotProduct_comm (variation _ _)]
  exact he

theorem tangential_components (h : Valid q P) {i : ℕ} (hi : i < q) (w : Weights n) :
    P.u i ⬝ᵥ variation w (P.p (i+1)) = P.u (i+1) ⬝ᵥ variation w (P.p (i+1)) := by
  rw [variation_sum_diff, dotProduct_sum, dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [dotProduct_smul, dotProduct_smul, specular_variation h hi]

theorem choose_perp (hn : 1 ≤ n) (hf : Full (n := n) v u) :
    ∃ Y : V n, u ⬝ᵥ Y = 0 ∧ Y ⬝ᵥ Y ≠ 0 := by
  obtain ⟨e, _, ha, _⟩ := hf
  let i := e none
  let j := e (some ⟨0,hn⟩)
  have hij : i ≠ j := e.injective.ne (by simp)
  let Y : V n := Pi.single j (u i) - Pi.single i (u j)
  refine ⟨Y, ?_, ?_⟩
  · rw [show Y = Pi.single j (u i) - Pi.single i (u j) from rfl, dotProduct_sub,
      dotProduct_single, dotProduct_single, mul_comm, sub_self]
  · have he : Y ⬝ᵥ Y = u i ^ 2 + u j ^ 2 := by
      dsimp only [Y]
      simp only [sub_dotProduct, single_dotProduct, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
      ring
    rw [he]
    intro h
    have hh := congrArg constantCoeff h
    rw [map_add, map_pow, map_pow, map_zero] at hh
    have hi : constantCoeff (u i) ≠ 0 := ha
    exact (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi)
      (sq_nonneg (constantCoeff (u j))))) hh

theorem pencil_nondegenerate (hn : 1 ≤ n) (h : Valid q P) (hq : 0 < q) :
    ∃ w, variation w (P.p 1) = 0 ∧
      variation w (P.u 0) ⬝ᵥ variation w (P.u 0) ≠ 0 := by
  obtain ⟨Y, hy, hh⟩ := choose_perp hn h.full
  obtain ⟨w, hw, he⟩ := first_lift h hq (X := 0) (dotProduct_zero _) hy
  exact ⟨w, hw, by rw [he]; exact hh⟩

theorem first_not_everywhere_normal (hn : 1 ≤ n) (h : Valid q P) (hq : 0 < q) :
    ¬ ∀ w, P.u 0 ⬝ᵥ variation w (P.p 1) = 0 := by
  intro he
  let G := P.graph 0
  let N := G.normal (P.p 1)
  let k := G.axes none
  have hk : N k = 1 := by simp [N, k, Graph.normal]
  have hu : P.u 0 = P.u 0 k • N := by
    funext j
    let X : V n := Pi.single j 1 - N j • Pi.single k 1
    have hx : N ⬝ᵥ X = 0 := by
      dsimp only [X]
      rw [dotProduct_sub, dotProduct_single_one, dotProduct_smul, dotProduct_single_one, hk,
        smul_eq_mul, mul_one, sub_self]
    obtain ⟨w, hw, _⟩ := first_lift h hq hx (Y := 0) (dotProduct_zero _)
    have hs := he w
    rw [hw] at hs
    dsimp only [X] at hs
    rw [dotProduct_sub, dotProduct_single_one, dotProduct_smul, dotProduct_single_one,
      smul_eq_mul, mul_comm (N j)] at hs
    exact sub_eq_zero.mp hs
  obtain ⟨w, hw, hp⟩ := first_pencil hn h hq
  have hN : variation w N = 0 := variation_normal_fixed (h.incidence 0 hq) hp
  have hd := congrArg (variation w) hu
  rw [variation_smul, hN, smul_zero, zero_add] at hd
  have hz := variation_unit (h.unit 0 (Nat.zero_le _)) w
  rw [hd, dotProduct_smul, smul_eq_mul] at hz
  have hne : P.u 0 ⬝ᵥ N ≠ 0 := fun hz' =>
    h.transverse 0 hq (hz' ▸ map_zero constantCoeff)
  rw [(mul_eq_zero.mp hz).resolve_right hne, zero_smul] at hd
  exact hw hd

end Ivrii.Formal
