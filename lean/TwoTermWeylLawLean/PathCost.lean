module

public import TwoTermWeylLawLean.ChargeDensity
public import TwoTermWeylLawLean.IntervalCost

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Charge

open Impact Collar

variable {d : ℕ} {Ω : Set (V d)} {r C c T : ℝ} {M : ℝ≥0∞} {z : State d} {o : Orbit d}

def amount (Ω : Set (V d)) (o : Orbit d) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, weight (alpha Ω o (i+1))

def bill (Ω : Set (V d)) (g : State d → ℝ≥0∞) (T : ℝ) (z : State d) : ℝ≥0∞ :=
  ∫⁻ t in Ico 0 (T+1), g (flow Ω t z)

theorem hit_positive (h : Regular Ω z o) (i : ℕ) : 0 < o.t (i+1) :=
  h.2.2.1.trans_le (h.mono.monotone (by omega))

theorem path_cost (hΩ : Domain Ω) (hb : Bounds Ω r C M)
    (hc : 0 < c) (hc' : c ≤ 1) (h : Regular Ω z o)
    (hs : ∀ i : ℤ, o.t i + c * alpha Ω o i ≤ o.t (i+1)) (n : ℕ) (ht : o.t n ≤ T) :
    ENNReal.ofReal ((amount Ω o n)^2) ≤
      ENNReal.ofReal (T+1) * bill Ω (density Ω r C c) T z := by
  let a := fun i : ℕ => c * alpha Ω o (i+1)
  let w := fun i : ℕ => weight (alpha Ω o (i+1))
  let B := fun i : ℕ => Ico (o.t (i+1)) (o.t (i+1) + a i)
  have ha (i : ℕ) : 0 < a i := mul_pos hc (alpha_range hΩ h _).1
  have ha' (i : ℕ) : a i ≤ 1 :=
    (mul_le_of_le_one_right hc.le (alpha_range hΩ h _).2).trans hc'
  have hd : (Finset.range n : Set ℕ).PairwiseDisjoint B := by
    apply Set.pairwiseDisjoint_iff.mpr
    rintro i _ j _ ⟨u,hi,hj⟩
    have hi' : u ∈ Ico (o.t (i+1)) (o.t (i+1+1)) := ⟨hi.1,hi.2.trans_le (hs _)⟩
    have hj' : u ∈ Ico (o.t (j+1)) (o.t (j+1+1)) := ⟨hj.1,hj.2.trans_le (hs _)⟩
    have := (h.idx_eq hi').symm.trans (h.idx_eq hj')
    omega
  have hl (i : ℕ) (_ : i ∈ Finset.range n) : volume (B i) = ENNReal.ofReal (a i) := by
    rw [Real.volume_Ico,add_sub_cancel_left]
  have hj (i : ℕ) (hi : i ∈ Finset.range n) : B i ⊆ Ico 0 (T+1) := by
    have hi' := Finset.mem_range.mp hi
    have hu := h.mono.monotone (show (i:ℤ)+1 ≤ (n:ℤ) by omega)
    exact Ico_subset_Ico (hit_positive h i).le (add_le_add (hu.trans ht) (ha' i))
  rw [show ENNReal.ofReal (T+1) = volume (Ico 0 (T+1)) by rw [Real.volume_Ico,sub_zero]]
  refine interval_cost (Finset.range n) a w ha B hd (fun _ _ => measurableSet_Ico) hl _ hj
    (fun t => density Ω r C c (flow Ω t z)) ?_
  intro i _ t htime
  apply density_dominates hc (alpha_range hΩ h (i+1))
  intro k hk
  unfold region
  split
  next hh =>
    have hv := hit_values hΩ.2.2.1 h (i+1)
    have hp := (width_range k).1
    apply residence hΩ.2.2.1 h hb hp.le hh.1 (s := o.t (i+1))
    · exact ⟨hv.1.trans_le (sq_nonneg _),hv.2.trans_le hk⟩
    exact ⟨htime.1,htime.2.le.trans (add_le_add le_rfl
      ((mul_le_of_le_one_left (alpha_range hΩ h _).1.le hc').trans hk))⟩
  exact mem_univ _

end Charge
end Weyl
