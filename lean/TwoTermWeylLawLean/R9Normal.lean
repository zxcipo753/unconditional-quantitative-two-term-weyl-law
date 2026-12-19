module
public import TwoTermWeylLawLean.R9RealRay

@[expose] public section
noncomputable section
open MvPowerSeries Matrix Ivrii.Formal
namespace Weyl.Jet.Bridge
variable {n q : ℕ} {K : Type} [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p u v : Ivrii.Formal.V n}

/-- Divide by one nonvanishing jump component to get a graph normal. -/
theorem normal_chart (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (ht : constantCoeff (u ⬝ᵥ (u-v)) ≠ 0)
    (hz : ∀ i, (u-v) ⬝ᵥ (fun b => pderiv i (p b)) = 0) :
    ∃ (a : Axes n) (N : Ivrii.Formal.V n), N (a none) = 1 ∧
      (∀ j, pderiv j (p (a none)) = ∑ i, -N (a (some i)) * pderiv j (p (a (some i)))) ∧
      constantCoeff (u ⬝ᵥ N) ≠ 0 ∧
      (N ⬝ᵥ N) • (u-v) = (2 * (u ⬝ᵥ N)) • N := by
  obtain ⟨k,hk⟩ : ∃ i, constantCoeff ((u-v) i) ≠ 0 := by
    by_contra! h
    apply ht
    simp only [dotProduct,map_sum,map_mul,h,mul_zero,Finset.sum_const_zero]
  let e : Axes n := Fintype.equivOfCardEq (by simp [Axis])
  let a := e.trans (Equiv.swap (e none) k)
  let b := (u-v) (a none)
  have hb : constantCoeff b ≠ 0 := by
    simpa only [b,a,Equiv.trans_apply,Equiv.swap_apply_left] using hk
  let N := b⁻¹ • (u-v)
  have h1 : N (a none) = 1 := MvPowerSeries.inv_mul_cancel b hb
  refine ⟨a,N,h1,?_,?_,?_⟩
  · intro j
    have hn : N ⬝ᵥ (fun i => pderiv j (p i)) = 0 := by
      rw [show N = b⁻¹ • (u-v) from rfl,smul_dotProduct,hz,smul_zero]
    rw [dotProduct,← Equiv.sum_comp a,Fintype.sum_option,h1,one_mul] at hn
    simp only [neg_mul,Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left hn
  · have hh : b * (u ⬝ᵥ N) = u ⬝ᵥ (u-v) := by
      rw [show N = b⁻¹ • (u-v) from rfl,dotProduct_smul,smul_eq_mul,← mul_assoc,
        mul_comm b,MvPowerSeries.inv_mul_cancel _ hb,one_mul]
    exact right_ne_zero_of_mul (by rw [← map_mul,hh]; exact ht :
      constantCoeff b * constantCoeff (u ⬝ᵥ N) ≠ 0)
  unfold N
  rw [smul_dotProduct,dotProduct_smul,dotProduct_smul,jump_sq hu hv,smul_smul (2 * _) b⁻¹ (u-v)]
  simp only [smul_eq_mul]
  congr 1
  ring

end Weyl.Jet.Bridge
