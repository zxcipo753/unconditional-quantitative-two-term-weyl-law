module
public import TwoTermWeylLawLean.R9Ivrii.RegularLead

/-! ## A chosen intersection along a power series line and its residual point -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K M : Type} [Field K] [Field M] [Algebra ℝ K] [Algebra ℝ M]
    [Algebra (PowerSeries K) M] [IsScalarTower ℝ (PowerSeries K) M]
    {e : Axes n} {a b : Fin n → PowerSeries K} {q : Axis n → M}
    {P : MvPolynomial (Axis n) ℝ} {o : Origin K M}

omit [Algebra ℝ K] [Algebra ℝ M] [IsScalarTower ℝ (PowerSeries K) M] in
theorem series_line (h : offset e q (algebraMap (PowerSeries K) M ∘ a) =
    algebraMap (PowerSeries K) M ∘ b) (i : Axis n) :
    algebraMap (PowerSeries K) M (foot e b i) +
    q (e none) * algebraMap (PowerSeries K) M (vector e a i) = q i := by
  rw [map_foot,map_vector,← h]
  exact congrFun (on_line e q _) i

theorem line_root (h : offset e q (algebraMap (PowerSeries K) M ∘ a) =
    algebraMap (PowerSeries K) M ∘ b) (hp : MvPolynomial.aeval q P = 0) :
    Polynomial.aeval (q (e none)) (restrict (foot e b) (vector e a) P) = 0 := by
  rw [Polynomial.aeval_def,
    restrict_eval (fun r => (IsScalarTower.algebraMap_apply ℝ (PowerSeries K) M r).symm)
      (series_line h),hp]

omit [Algebra ℝ K] [Algebra ℝ M] [IsScalarTower ℝ (PowerSeries K) M] in
theorem point_residue (h : offset e q (algebraMap (PowerSeries K) M ∘ a) =
    algebraMap (PowerSeries K) M ∘ b) {t : K} (ht : o.Res (q (e none)) t) :
    let z := foot e (constantCoeff ∘ b) + t • vector e (constantCoeff ∘ a)
    (∀ i, o.Res (q i) (z i)) ∧ offset e z (constantCoeff ∘ a) = constantCoeff ∘ b := by
  intro z
  constructor
  · intro i
    have hh := (o.series (foot e b i)).add (ht.mul (o.series (vector e a i)))
    rw [series_line h,map_foot,map_vector] at hh
    exact hh
  · funext i
    simp [z,offset,side,foot,vector,mul_comm]

theorem derivative_value {t : K} (P : MvPolynomial (Axis n) ℝ) :
    Polynomial.eval₂ constantCoeff t (Polynomial.derivative
      (restrict (foot e b) (vector e a) P)) =
    gradient P (foot e (constantCoeff ∘ b) + t • vector e (constantCoeff ∘ a)) ⬝ᵥ
      vector e (constantCoeff ∘ a) := by
  apply restrict_deriv (coeff_real K) _ (map_vector e _ a)
  intro i
  rw [map_foot,map_vector]
  rfl

end Ivrii.Formal.NullArc
