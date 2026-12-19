module
public import TwoTermWeylLawLean.R9Ivrii.NullFrame

/-! ## Constant lifts of directions and real coefficients at the arc origin -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {K M : Type} [Field K] [Field M] [Algebra (PowerSeries K) M]
    {n : ℕ} {a b : Fin n → K}

def constantMap (M : Type) [Field M] [Algebra (PowerSeries K) M] : K →+* M :=
  (algebraMap (PowerSeries K) M).comp PowerSeries.C

theorem mapped_null (M : Type) [Field M] [Algebra (PowerSeries K) M]
    (h : cone a = 0) : cone (constantMap M ∘ a) = 0 := by
  simpa [cone,Function.comp_def] using congrArg (constantMap M) h

variable [Algebra ℝ K] [Algebra ℝ M] [IsScalarTower ℝ (PowerSeries K) M]
    (o : Origin K M)

theorem constant_real (r : ℝ) : constantMap M (algebraMap ℝ K r) = algebraMap ℝ M r := by
  rw [IsScalarTower.algebraMap_apply ℝ (PowerSeries K) M,PowerSeries.algebraMap_apply]
  rfl

theorem Origin.real (r : ℝ) : o.Res (algebraMap ℝ M r) (algebraMap ℝ K r) := by
  rw [← constant_real (K := K)]
  exact o.constant _

omit [Algebra ℝ K] [Algebra ℝ M] [IsScalarTower ℝ (PowerSeries K) M] in
theorem Origin.short_residue {q : Axis n → M} {z : Axis n → K} (e : Axes n)
    (hq : ∀ i, o.Res (q i) (z i)) (a : Fin n → K) (r : Fin n) (j : Others r ⊕ Fin n) :
    o.Res (short r (constantMap M ∘ a) (offset e q (constantMap M ∘ a)) j)
      (short r a (offset e z a) j) := by
  cases j with
  | inl i => exact o.constant _
  | inr i => exact (hq (e (some i))).sub ((o.constant _).mul (hq _))

end Ivrii.Formal.NullArc
