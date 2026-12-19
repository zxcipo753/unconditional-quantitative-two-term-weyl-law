module
public import TwoTermWeylLawLean.R9Ivrii.Differential
import Mathlib.Tactic.Ring

/-! ## Commutators of infinitesimal variations of a full formal ray

The direction coefficients depend on the ray. Their commutator accounts
for differentiating the coefficients themselves. -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ}

theorem partial_comm (i j : Vars n) (f : R n) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  by_cases h : i = j
  · rw [h]
  ext d
  simp only [coeff_pderiv,_root_.add_apply,Finsupp.single_eq_of_ne h,
    Finsupp.single_eq_of_ne (Ne.symm h),add_zero]
  rw [add_right_comm d,mul_right_comm]

def commWeights (v w : Weights n) : Weights n :=
  fun i => vary v (w i) - vary w (v i)

theorem vary_comm (v w : Weights n) (f : R n) :
    vary v (vary w f) = vary w (vary v f) + vary (commWeights v w) f := by
  have he : (∑ i, w i * vary v (pderiv i f)) = ∑ i, v i * vary w (pderiv i f) := by
    simp only [vary_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [partial_comm,mul_left_comm]
  have hm (a b : Weights n) : vary a (vary b f) =
      (∑ i, b i * vary a (pderiv i f)) + ∑ i, vary a (b i) * pderiv i f := by
    rw [vary_apply b,map_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (pderiv _ f)]
  rw [hm,hm w v,he,vary_apply (commWeights _ _)]
  simp only [commWeights,sub_mul,Finset.sum_sub_distrib]
  ring

theorem variation_comm (v w : Weights n) (p : V n) :
    variation v (variation w p) = variation w (variation v p) + variation (commWeights v w) p := by
  funext i
  exact vary_comm v w _

theorem vary_two (w : Weights n) : vary w 2 = 0 := by
  rw [← one_add_one_eq_two,map_add,Derivation.map_one_eq_zero,add_zero]

theorem variation_zero (w : Weights n) : variation w 0 = 0 := by
  funext i
  exact map_zero (vary w)

theorem variation_neg (w : Weights n) (u : V n) : variation w (-u) = -variation w u := by
  funext i
  exact map_neg _ _

end Ivrii.Formal
