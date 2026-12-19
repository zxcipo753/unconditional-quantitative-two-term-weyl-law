module
public import TwoTermWeylLawLean.R9Ivrii.ConjugateDerivatives

/-! ## The common constants in an algebraic extension -/

public section
noncomputable section
open Set
namespace Ivrii.Formal

open Polynomial
variable {K L M I : Type} [Field K] [Field L] [Field M]

theorem stationary_minpoly [Algebra L M] {z : M} (hz : IsAlgebraic L z)
    (d : Derivation ℤ L L) (e : Derivation ℤ M M)
    (he : ∀ x, e (algebraMap L M x) = algebraMap L M (d x)) (h : e z = 0) :
    ∀ j, d ((minpoly L z).coeff j) = 0 := by
  let _ : Differential L := ⟨d⟩
  let _ : Differential M := ⟨e⟩
  let _ : DifferentialAlgebra L M := ⟨he⟩
  let p := minpoly L z
  let q := Differential.mapCoeffs p
  have h0 : aeval z p = 0 := minpoly.aeval _ _
  have hm : p.Monic := minpoly.monic hz.isIntegral
  have hv := Differential.deriv_aeval_eq z p
  change e (aeval z p) = aeval z q + aeval z (derivative p) * e z at hv
  rw [h0,map_zero,h,mul_zero,add_zero] at hv
  have hq : q = 0 := by
    by_contra hq
    have hl : p.natDegree ≤ q.natDegree :=
      natDegree_le_of_dvd (minpoly.dvd L z hv.symm) hq
    apply leadingCoeff_ne_zero.mpr hq
    rw [← coeff_natDegree]
    change d (p.coeff q.natDegree) = 0
    rcases hl.eq_or_lt with heq|hlt
    · rw [← heq,coeff_natDegree,hm,Derivation.map_one_eq_zero]
    · rw [coeff_eq_zero_of_natDegree_lt hlt,map_zero]
  intro j
  change q.coeff j = 0
  rw [hq,coeff_zero]

theorem extended_constant_algebraic [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] {d : I → Derivation ℤ L L} {e : I → Derivation ℤ M M}
    {z : M} (hz : IsAlgebraic L z)
    (hd : ∀ x ∈ stationary d, ∃ a : K, x = algebraMap K L a)
    (he : ∀ i x, e i (algebraMap L M x) = algebraMap L M (d i x))
    (h : z ∈ stationary e) : IsAlgebraic K z := by
  have hp : minpoly L z ∈ lifts (algebraMap K L) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro j
    obtain ⟨a,ha⟩ := hd ((minpoly L z).coeff j)
      (fun i => stationary_minpoly hz (d i) (e i) (he i) (h i) j)
    exact ⟨a,ha.symm⟩
  obtain ⟨p,hp⟩ := hp
  change p.map (algebraMap K L) = minpoly L z at hp
  refine ⟨p,fun h0 => minpoly.ne_zero hz.isIntegral ?_,?_⟩
  · rw [← hp,h0,Polynomial.map_zero]
  · rw [← aeval_map_algebraMap L z p,hp,minpoly.aeval]

theorem algebraic_is_constant [CharZero K] [Algebra K M] {z : M}
    (hz : IsAlgebraic K z) (e : Derivation ℤ M M)
    (h : ∀ x, e (algebraMap K M x) = 0) : e z = 0 := by
  let _ : Differential K := ⟨0⟩
  let _ : Differential M := ⟨e⟩
  let _ : DifferentialAlgebra K M := ⟨fun x => (h x).trans (map_zero _).symm⟩
  let p := minpoly K z
  have h0 : aeval z p = 0 := minpoly.aeval _ _
  have hv : Differential.mapCoeffs p = 0 := by
    ext i
    rw [Differential.coeff_mapCoeffs,coeff_zero]
    rfl
  have hd := Differential.deriv_aeval_eq z p
  rw [h0,map_zero,hv,map_zero,zero_add] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left
    ((minpoly.irreducible hz.isIntegral).separable.aeval_derivative_ne_zero h0)

end Ivrii.Formal
