module
public import TwoTermWeylLawLean.R9Ivrii.ArcPath

/-! ## A simple zero prevents a square in the fraction field of the arc -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {K M : Type} [Field K] [Field M] [Algebra (PowerSeries K) M]
    {s : PowerSeries K}

def fractions (o : Origin K M) : Subfield M :=
  (IsFractionRing.lift (K := FractionRing (PowerSeries K)) o.inj).fieldRange

theorem in_fractions (o : Origin K M) (x : PowerSeries K) :
    algebraMap (PowerSeries K) M x ∈ fractions o :=
  RingHom.mem_fieldRange.mpr ⟨algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) x,
    IsFractionRing.lift_algebraMap o.inj x⟩

theorem first_square (x : PowerSeries K) (h : x ^ 2 = s) (h0 : constantCoeff s = 0) :
    coeff 1 s = 0 := by
  rw [← h,map_pow] at h0
  rw [← h,pow_two,coeff_one_mul,sq_eq_zero_iff.mp h0,mul_zero,add_zero]

theorem square_exclusion (o : Origin K M) (h0 : constantCoeff s = 0)
    (h1 : coeff 1 s ≠ 0) {u : M} (hu : u ^ 2 = algebraMap (PowerSeries K) M s) :
    u ∉ fractions o := by
  let T := FractionRing (PowerSeries K)
  let f : T →+* M := IsFractionRing.lift o.inj
  intro hm
  obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp hm
  have he : x ^ 2 = algebraMap (PowerSeries K) T s := by
    apply f.injective
    rw [map_pow,show f x = u from hx,hu]
    exact (IsFractionRing.lift_algebraMap o.inj s).symm
  have hi : IsIntegral (PowerSeries K) (x ^ 2) := he.symm ▸ isIntegral_algebraMap
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := PowerSeries K) (by decide : 0 < 2) hi
  apply h1
  apply first_square y _ h0
  apply IsFractionRing.injective (PowerSeries K) T
  rw [map_pow,hy,he]

end Ivrii.Formal.NullArc
