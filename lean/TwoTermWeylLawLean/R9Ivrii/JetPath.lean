module
public import TwoTermWeylLawLean.R9Ivrii.JetRing
import Mathlib.Tactic.LinearCombination

/-! ## Closing jets and stationarity of the truncated perimeter -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q k : ℕ} {P : Path n} {u v : V n}

def JetCloses (P : Path n) (q k : ℕ) : Prop :=
  (∀ i, jet k (P.u q i) = jet k (P.u 0 i)) ∧
  (∀ i, jet k (P.p q i) = jet k (P.p 0 i))

theorem jet_dot (he : ∀ i, jet k (u i) = jet k (v i)) (w : V n) :
    jet k (u ⬝ᵥ w) = jet k (v ⬝ᵥ w) := by
  rw [dotProduct,dotProduct,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_mul,he i]

theorem jet_total (h : Valid q P) (hc : JetCloses P q (k+1)) :
    let L := ∑ i ∈ Finset.range q, P.travel i
    jet (k+1) L = jet (k+1) (C (constantCoeff L)) := by
  intro L
  apply jet_constant
  intro w
  rw [vary_apply,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  have he : ∀ i, jet k (diff j (P.p q) i) = jet k (diff j (P.p 0) i) :=
    fun i => jet_partial (hc.2 i) j
  unfold L
  rw [map_mul,variation_sum h,map_sub,jet_dot (u := P.u q) (v := P.u 0)
    (fun i => jet_down (hc.1 i)),dotProduct_comm (P.u 0),jet_dot he,
    dotProduct_comm (P.u 0),sub_self,mul_zero]

theorem jet_perimeter (h : Valid 3 P) (hc : JetCloses P 3 2) :
    jet 2 (perimeter P) = jet 2 (C (constantCoeff (perimeter P))) := by
  have he : perimeter P = ∑ i ∈ Finset.range 3, P.travel i := by
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,perimeter]
    ring
  rw [he]
  exact jet_total h hc

theorem jet_closure (h : Valid 3 P) (hc : JetCloses P 3 k) (i : Axis n) :
    jet k ((P.travel 2 • P.u 2) i) = jet k ((-(P.travel 1 • P.u 1 + P.travel 0 • P.u 0)) i) := by
  have h0 : P.p 1 = P.p 0 + P.travel 0 • P.u 0 := h.line 0 (by decide)
  have h1 : P.p 2 = P.p 1 + P.travel 1 • P.u 1 := h.line 1 (by decide)
  have h2 : P.p 3 = P.p 2 + P.travel 2 • P.u 2 := h.line 2 (by decide)
  have he := hc.2 i
  rw [h2,h1,h0] at he
  simp only [Pi.add_apply,Pi.neg_apply,map_add,map_neg] at he ⊢
  linear_combination he

end Ivrii.Formal
