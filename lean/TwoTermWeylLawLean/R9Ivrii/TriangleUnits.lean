module
public import TwoTermWeylLawLean.R9Ivrii.JetMetric
import Mathlib.Tactic.LinearCombination

/-! ## The three side factors at a transverse central triangle -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n k : ℕ} {P : Path n} {u v r : V n} {x y z L : R n}

theorem rotate_side (he : ∀ i, jet k ((y • r) i) = jet k ((-(x • v + z • u)) i))
    (i : Axis n) : jet k ((z • u) i) = jet k ((-(y • r + x • v)) i) := by
  have hh := he i
  simp only [Pi.neg_apply,Pi.add_apply,map_neg,map_add] at hh ⊢
  linear_combination hh

theorem opposite_side_unit (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hr : r ⬝ᵥ r = 1)
    (he : ∀ i, jet k ((y • r) i) = jet k ((-(x • v + z • u)) i))
    (ht : constantCoeff (1-u ⬝ᵥ v) ≠ 0)
    (hx : constantCoeff x ≠ 0) (hz : constantCoeff z ≠ 0) (hl : x+y+z = L) :
    constantCoeff (L-2*y) ≠ 0 := by
  have hd := jet_center (jet_triangle_metric hu hv hr he)
  rw [show 2*x+2*z-(x+y+z) = L-2*y by rw [← hl]; ring,
    map_mul constantCoeff (x+y+z),map_mul,map_mul,map_mul,map_ofNat] at hd
  exact right_ne_zero_of_mul (hd.symm.trans_ne
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hx) hz) ht))

theorem central_sides (h : Valid 3 P) (hc : JetCloses P 3 k)
    (ht : ∀ i < 3, constantCoeff (P.travel i) ≠ 0) :
    constantCoeff (perimeter P-2*P.travel 1) ≠ 0 ∧
    constantCoeff (perimeter P-2*P.travel 0) ≠ 0 := by
  have hu := h.unit 0 (by decide)
  have hv := h.unit 1 (by decide)
  have hr := h.unit 2 (by decide)
  have he := rotate_side (jet_closure h hc)
  have hm : constantCoeff (1 - P.u 2 ⬝ᵥ P.u 0) ≠ 0 := by
    have he' := jet_center (jet_dot hc.1 (P.u 2))
    rw [dotProduct_comm (P.u 3),dotProduct_comm (P.u 0)] at he'
    have hn := central_transverse_angle h (i := 2) (by decide)
    rw [map_sub] at hn ⊢
    rw [← he']
    exact hn
  exact ⟨opposite_side_unit hr hu hv (rotate_side he) hm (ht 0 (by decide)) (ht 2 (by decide))
    (by unfold perimeter; ac_rfl),opposite_side_unit hv hr hu he
      (central_transverse_angle h (i := 1) (by decide)) (ht 2 (by decide)) (ht 1 (by decide))
      (by unfold perimeter; ac_rfl)⟩

end Ivrii.Formal
