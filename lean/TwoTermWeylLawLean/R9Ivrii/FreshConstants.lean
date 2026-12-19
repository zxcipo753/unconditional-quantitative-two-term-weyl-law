module
public import TwoTermWeylLawLean.R9Ivrii.FreeCut

/-! ## New constant parameters stay independent over the old arc fraction field -/

public section
noncomputable section
open PowerSeries
open scoped nonZeroDivisors
namespace Ivrii.Formal.NullArc

variable {I K B T U : Type} [Field K] [Field B] [Field T] [Field U]
    [Algebra (PowerSeries K) T] [IsFractionRing (PowerSeries K) T]
    [Algebra (PowerSeries B) U] [IsFractionRing (PowerSeries B) U]
    {z : I → B}

theorem series_independent [Algebra K B] (hz : LinearIndependent K z)
    (s : Finset I) (r : I → PowerSeries K)
    (h : ∑ i ∈ s, map (algebraMap K B) (r i) * C (z i) = 0) (i : I) (hi : i ∈ s) :
    r i = 0 := by
  apply PowerSeries.ext
  intro n
  have ht := congrArg (coeff n) h
  simp only [map_sum,coeff_mul_C,coeff_map,map_zero] at ht
  rw [map_zero]
  exact linearIndependent_iff'.mp hz s (fun j => coeff n (r j))
    (by simpa only [Algebra.smul_def] using ht) i hi

theorem fraction_independent [Algebra K B] (k : T →+* U)
    (hk : ∀ t : PowerSeries K, k (algebraMap (PowerSeries K) T t) =
      algebraMap (PowerSeries B) U (map (algebraMap K B) t))
    (hz : LinearIndependent K z) :
    let _ := k.toAlgebra
    LinearIndependent T (constantMap U ∘ z) := by
  let _ := k.toAlgebra
  let _ : Algebra (PowerSeries K) U := (k.comp (algebraMap (PowerSeries K) T)).toAlgebra
  let _ : IsScalarTower (PowerSeries K) T U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply LinearIndependent.localization T (PowerSeries K)⁰
  apply linearIndependent_iff'.mpr
  intro s r h i hi
  refine series_independent hz s r ?_ i hi
  apply IsFractionRing.injective (PowerSeries B) U
  rw [map_sum,map_zero,← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul,← hk,Algebra.smul_def]
  rfl

theorem fresh_constants (j : K →+* B) (k : T →+* U)
    (hk : ∀ t : PowerSeries K, k (algebraMap (PowerSeries K) T t) =
      algebraMap (PowerSeries B) U (map j t))
    (hz : AlgebraicIndependent j.fieldRange z) :
    AlgebraicIndependent k.fieldRange (constantMap U ∘ z) := by
  let _ := j.toAlgebra
  let _ := k.toAlgebra
  have hz' := (monomial_independence K z).mp (independent_along j hz)
  have hi := fraction_independent k hk hz'
  apply independent_fieldRange (K := T)
  apply (monomial_independence T _).mpr
  convert hi using 1
  funext d
  simp only [Function.comp_apply,Finsupp.prod,map_prod,map_pow]

end Ivrii.Formal.NullArc
