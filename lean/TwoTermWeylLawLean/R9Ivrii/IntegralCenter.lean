module
public import TwoTermWeylLawLean.R9Ivrii.SeriesHensel
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.GoingUp

/-! ## A residue map on all elements integral over the power series ring

One choice of a prime over the parameter specializes all the contacts
simultaneously. The coefficient field is algebraically closed. -/

public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {K : Type} [Field K] [IsAlgClosed K]

theorem extend_specialization {S B : Type} [CommRing S] [CommRing B] [Algebra S B]
    [Algebra.IsIntegral S B] (hinj : Function.Injective (algebraMap S B))
    (c : S →+* K) (d : K →+* S) (hd : ∀ x, c (d x) = x) :
    ∃ ρ : B →+* K, ∀ x, ρ (algebraMap S B x) = c x := by
  let _ := (faithfulSMul_iff_algebraMap_injective S B).mpr hinj
  let _ : (RingHom.ker c).IsPrime := RingHom.ker_isPrime c
  obtain ⟨Q,_,hp,hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker c)
    (⊥ : Ideal B) (by rw [Ideal.under_bot]; exact bot_le)
  let π := Ideal.Quotient.mk Q
  let j := π.comp (algebraMap S B)
  let _ : Algebra K (B ⧸ Q) := (j.comp d).toAlgebra
  have he : (algebraMap K (B ⧸ Q)).comp c = π.comp (algebraMap S B) := by
    ext x
    change j (d (c x)) = j x
    rw [← sub_eq_zero,← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← Ideal.mem_under S,hQ,RingHom.mem_ker,map_sub,hd,sub_self]
  have hi (b : B ⧸ Q) : IsIntegral K b := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact IsIntegral.map_of_comp_eq c π he (Algebra.IsIntegral.isIntegral a)
  let _ : Algebra.IsAlgebraic K (B ⧸ Q) := ⟨fun x => (hi x).isAlgebraic⟩
  let φ : (B ⧸ Q) →ₐ[K] K := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp π,fun x => ?_⟩
  change φ ((π.comp (algebraMap S B)) x) = c x
  rw [← he,RingHom.comp_apply,φ.commutes]
  rfl

theorem integral_center {M : Type} [Field M] [Algebra (PowerSeries K) M]
    (hinj : Function.Injective (algebraMap (PowerSeries K) M)) :
    ∃ ρ : integralClosure (PowerSeries K) M →+* K, ∀ x,
      ρ (algebraMap (PowerSeries K) _ x) = PowerSeries.constantCoeff x := by
  apply extend_specialization _ _ PowerSeries.C PowerSeries.constantCoeff_C
  exact fun _ _ he => hinj (congrArg Subtype.val he)

end Ivrii.Formal.NullArc
