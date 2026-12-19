module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.DifferentialPoint
public import TwoTermWeylLawLean.R9Ivrii.SeriesDifferential
public import TwoTermWeylLawLean.R9Ivrii.FractionCommute

/-! # Commuting derivations on the fraction field of the series ring -/
@[expose] public section
noncomputable section
open Set MvPowerSeries
namespace Ivrii.AppendixA.Diff
open Formal
variable {σ K : Type} [Field K]

abbrev Series (σ K : Type) := MvPowerSeries σ K
abbrev Frac (σ K : Type) [Field K] := FractionRing (Series σ K)

def part (i : σ) : Derivation ℤ (Series σ K) (Series σ K) :=
  Derivation.mk' (pderiv (R := K) i).toLinearMap.toAddMonoidHom.toIntLinearMap
    (fun x y => (pderiv i).leibniz x y)

theorem series_comm (i j : σ) (f : Series σ K) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  by_cases h : i = j
  · rw [h]
  ext d
  simp only [coeff_pderiv,_root_.add_apply,Finsupp.single_eq_of_ne h,
    Finsupp.single_eq_of_ne (Ne.symm h),add_zero]
  rw [add_right_comm d,mul_right_comm]

theorem derivs [IsDomain (Series σ K)] (L : Type) [Field L] [Algebra (Series σ K) L] [IsFractionRing (Series σ K) L] :
    ∃ D : σ → Derivation ℤ L L, Commutes D ∧
      ∀ i f, D i (algebraMap (Series σ K) L f) =
        algebraMap (Series σ K) L (pderiv i f) := by
  let ι := algebraMap (Series σ K) L
  choose D hd using fun i : σ => Transport.fraction_extension (A := Series σ K) L (part (K := K) i)
  have he (i : σ) (f : Series σ K) : D i (ι f) = ι (pderiv i f) := hd i f
  refine ⟨D,?_,he⟩
  intro i j z
  have h (f) : D i (D j (ι f)) = D j (D i (ι f)) := by rw [he,he,he,he,series_comm]
  obtain ⟨f,g,hg,hz⟩ := IsFractionRing.div_surjective (Series σ K) z
  have hn : ι g ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hg
  have hf := commutator_product (D i) (D j) z (ι g)
  rw [(eq_div_iff hn).mp hz.symm,h f,h g,sub_self,sub_self,mul_zero,zero_add] at hf
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_left hn)

structure Realization (σ K : Type) [Field K] where
  B : Subring (Series σ K)
  m : B →+* Series σ ℝ
  closed : ∀ i, ∀ x ∈ B, pderiv i x ∈ B
  deriv : ∀ i (x : B), pderiv i (m x) = m ⟨pderiv i x.val,closed i _ x.2⟩

end Ivrii.AppendixA.Diff
