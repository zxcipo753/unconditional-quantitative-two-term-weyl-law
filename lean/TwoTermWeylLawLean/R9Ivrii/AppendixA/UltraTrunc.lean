module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.Precision
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.NextScale

/-! # The truncation map is multiplicative modulo negligible errors -/
@[expose] public section
noncomputable section
open Polynomial Filter Set
namespace Ivrii.AppendixA.Diff
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

local notation "ι" => diag K (hyperfilter ℕ)
local notation "τ" => ultra K (hyperfilter ℕ)
namespace Scale
variable (s : Scale K)
variable {A : Type} [Field A] (f : A →+* K)

def approx (x : PowerSeries A) : NextField K :=
  τ (fun m => (PowerSeries.trunc (m+1) x).eval₂ f s.b⁻¹)

omit [IsStrictOrderedRing K] in
theorem approx_one : s.approx f 1 = 1 := by
  unfold approx
  simp only [PowerSeries.trunc_one,eval₂_one]
  rfl

omit [IsStrictOrderedRing K] in
theorem approx_add (x y : PowerSeries A) :
    s.approx f (x+y) = s.approx f x + s.approx f y := by
  unfold approx
  simp only [map_add,eval₂_add]
  rfl

theorem approx_bound (h : ∀ a, |f a| ≤ s.b) (x : PowerSeries A) :
    s.approx f x ∈ s.next.modr :=
  s.next_bound _ (fun _ => eval_bound h _)

theorem approx_mul (h : ∀ a, |f a| ≤ s.b) (x y : PowerSeries A) :
    s.next.Tiny (s.approx f (x*y) - s.approx f x * s.approx f y) := by
  unfold approx
  rw [← map_mul,← map_sub]
  apply s.next_tiny
  intro n
  filter_upwards [eventually_gt_atTop n] with m hm
  rw [Pi.sub_apply,Pi.mul_apply,← eval₂_mul,← eval₂_sub]
  obtain ⟨q,hq⟩ := precision x y (m+1)
  rw [hq,eval₂_mul,eval₂_pow,eval₂_X]
  exact s.decay (eval_bound h q) (by omega)

theorem approx_pow (n : ℕ) :
    ¬ s.next.Tiny (s.approx f (PowerSeries.X ^ n)) := by
  have he : s.approx f (PowerSeries.X ^ n) = ι (s.b⁻¹ ^ n) := by
    apply Germ.coe_eq.mpr
    filter_upwards [(eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop] with m hm
    have ht := PowerSeries.trunc_coe_eq_self (n := m+1) (f := (X : A[X])^n)
      (by rw [natDegree_X_pow]; omega)
    rw [Polynomial.coe_pow,Polynomial.coe_X] at ht
    change (PowerSeries.trunc (m+1) (PowerSeries.X ^ n : PowerSeries A)).eval₂ f s.b⁻¹ =
      s.b⁻¹ ^ n
    rw [ht,eval₂_pow,eval₂_X]
  rw [he]
  exact s.next_parameter n

end Scale
end Ivrii.AppendixA.Diff
