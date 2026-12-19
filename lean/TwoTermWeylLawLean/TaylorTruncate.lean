module

public import TwoTermWeylLawLean.SmoothSymmetry
public import TwoTermWeylLawLean.JetCalculus

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Taylor truncation at the origin, with factorials on the
coefficients rather than in the definition of a trial. -/
def coeffs (n : ℕ) (f : V k → F) : FormalMultilinearSeries ℝ (V k) F :=
  fun i => if i ≤ n then (i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i f 0 else 0

def truncate (n : ℕ) (f : V k → F) (x : V k) : F :=
  ∑ i ∈ Finset.range (n+1), coeffs n f i (fun _ => x)

theorem trunc_series (n : ℕ) (f : V k → F) :
    HasFiniteFPowerSeriesOnBall (truncate n f) (coeffs n f) 0 (n+1) ⊤ := by
  apply HasFiniteFPowerSeriesOnBall.mk' _ (by simp)
  · intro y _
    rw [zero_add]
    rfl
  · intro m hm
    simp only [coeffs,ite_eq_right (by omega : ¬m ≤ n)]

theorem trunc_deriv [CompleteSpace F] {f : V k → F} (hf : ContDiffAt ℝ j f 0)
    {n : ℕ} (hn : n ≤ j) :
    iteratedFDeriv ℝ n (truncate j f) 0 = iteratedFDeriv ℝ n f 0 := by
  ext v
  rw [(trunc_series j f).toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace]
  have hh : ContDiffAt ℝ n f 0 := hf.of_le (by exact_mod_cast hn)
  have he (σ : Equiv.Perm (Fin n)) :
      coeffs j f n (fun i => v (σ i)) =
        (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f 0 v := by
    rw [coeffs,ite_eq_left hn,smul_apply]
    exact congrArg (fun y => (n.factorial : ℝ)⁻¹ • y) (smooth_permute hh σ v)
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀
    (by exact_mod_cast Nat.factorial_ne_zero n),one_smul]

theorem trunc_same [CompleteSpace F] {f : V k → F} (hf : ContDiffAt ℝ j f 0) :
    same j (truncate j f) f := by
  refine ⟨?_,fun _ hi => trunc_deriv hf hi⟩
  have he := trunc_deriv hf (Nat.zero_le j)
  exact congrArg (fun D : V k [×0]→L[ℝ] F => D (fun _ => 0)) he

end Jet
end Weyl
