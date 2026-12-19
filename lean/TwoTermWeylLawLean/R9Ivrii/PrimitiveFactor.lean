module
public import TwoTermWeylLawLean.R9Ivrii.AdicRoot
public import TwoTermWeylLawLean.R9Ivrii.GenericPencil
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-! ## Clearing the denominators of one prescribed factor on the arc -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal.NullArc

variable {S T : Type} [CommRing S] [IsDomain S] [IsGCDMonoid S] [Field T]
    [Algebra S T] [IsFractionRing S T]

theorem primitive_factor (p : T[X]) (hp : p ≠ 0) :
    ∃ (q : S[X]) (b : T), q.IsPrimitive ∧ b ≠ 0 ∧
      q.map (algebraMap S T) = C b * p ∧ q.natDegree = p.natDegree := by
  let _ : NormalizedGCDMonoid S := Nonempty.some inferInstance
  let g := IsLocalization.integerNormalization (nonZeroDivisors S) p
  obtain ⟨c,hc,(he : g.map _ = _)⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors S) p
  let f := algebraMap S T
  have hc' : f c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  have hg : g ≠ 0 := fun h => hp (IsFractionRing.integerNormalization_eq_zero_iff.mp h)
  have ht : f g.content ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective S T)).mpr
    (mt content_eq_zero_iff.mp hg)
  have hh : g.primPart.map f = C ((f g.content)⁻¹ * f c) * p := by
    rw [RingHom.map_mul,mul_assoc,← show g.map f = C (f c) * p by
      rw [Algebra.smul_def,Polynomial.algebraMap_apply] at he
      exact he]
    conv => rhs; rhs; rw [g.eq_C_content_mul_primPart]
    rw [Polynomial.map_mul,map_C,← mul_assoc,← RingHom.map_mul,inv_mul_cancel₀ ht,map_one,one_mul]
  have hb := mul_ne_zero (inv_ne_zero ht) hc'
  refine ⟨g.primPart,_,g.isPrimitive_primPart,hb,hh,?_⟩
  rw [← natDegree_map_eq_of_injective (show Function.Injective f from IsFractionRing.injective S T),
    hh,natDegree_C_mul hb]

theorem primitive_divides {p : T[X]} {q r : S[X]} {b : T} (hq : q.IsPrimitive)
    (he : q.map (algebraMap S T) = C b * p) (hb : b ≠ 0)
    (hd : p ∣ r.map (algebraMap S T)) : q ∣ r := by
  apply (hq.dvd_iff_fraction_map_dvd_fraction_map T).mpr
  rw [he]
  obtain ⟨u,hu⟩ := hd
  refine ⟨C b⁻¹ * u,?_⟩
  rw [hu,mul_mul_mul_comm,← RingHom.map_mul,mul_inv_cancel₀ hb,map_one,one_mul]

end Ivrii.Formal.NullArc
