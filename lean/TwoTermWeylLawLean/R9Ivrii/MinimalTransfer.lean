module
public import TwoTermWeylLawLean.R9Ivrii.SecantFold

/-! ## Transport of the conjugate's minimal polynomial to the secant -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal

variable {L M : Type} [Field L] [Field M] {F E : Subfield L} {j : F →+* M}
    {R : RayPlane L} {T : RayPlane M} {z : L}

theorem Intertwines.restrict {D : Derivation ℤ L L} {d : Derivation ℤ M M}
    (h : Intertwines j D d) :
    ∃ δ : Derivation ℤ F F, (∀ v, D (algebraMap F L v) = algebraMap F L (δ v)) ∧
      ∀ v, d (j v) = j (δ v) := by
  obtain ⟨δ,hδ⟩ := restrict_derivation (K := F) D (fun v hv => (h ⟨v,hv⟩).mem)
  refine ⟨δ,fun v => (hδ v).symm,fun v => ?_⟩
  have he := h v
  rw [← hδ] at he
  exact (he.eval (δ v).2).symm

theorem minimal_transfer (ha : Intertwines j R.A T.A) (hb : Intertwines j R.B T.B)
    (hz : R.D z z = 0) (hm : IsAlgebraic F z) :
    ∃ a : M, pencilPolynomial T.A T.B ((minpoly F z).map j) =
      C a * (minpoly F z).map j := by
  obtain ⟨A,hA,hA'⟩ := ha.restrict
  obtain ⟨B,hB,hB'⟩ := hb.restrict
  obtain ⟨a,h⟩ := pencil_minpoly hA hB (z := z) hz hm
  exact ⟨j a,by rw [← pencilPolynomial_map j hA' hB',h,Polynomial.map_mul,map_C]⟩

theorem minimal_nonzero (hm : IsAlgebraic F z) (v : F) (hne : z ≠ (v : L)) :
    ((minpoly F z).map j).eval (j v) ≠ 0 := by
  rw [eval_map_apply]
  intro he
  have hv : (minpoly F z).eval v = 0 := j.injective (he.trans (map_zero _).symm)
  have ha : aeval (algebraMap F L v) (minpoly F z) = 0 := by
    rw [aeval_def,eval₂_at_apply,hv,map_zero]
  have hp := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hm.isIntegral) ha
    (minpoly.monic hm.isIntegral)
  rw [minpoly.eq_X_sub_C] at hp
  have hz := minpoly.aeval F z
  rw [hp,map_sub,aeval_X,aeval_C] at hz
  exact hne (sub_eq_zero.mp hz)

theorem minimal_scalar (hm : IsAlgebraic F z) (ht : Transcendental E z) (n : ℕ) :
    ((minpoly F z).map j).eval (n : M) ≠ 0 := by
  have h : z ≠ ((n : F) : L) := by
    intro he
    apply ht
    rw [he]
    change IsAlgebraic E (algebraMap F L (n : F))
    rw [map_natCast,← map_natCast (algebraMap E L) n]
    exact isAlgebraic_algebraMap _
  have hf := minimal_nonzero (j := j) hm (n : F) h
  rwa [map_natCast] at hf

theorem minimal_free (hm : IsAlgebraic F z) {r : M} (hr : Transcendental j.fieldRange r) :
    ((minpoly F z).map j).eval r ≠ 0 := by
  have ho : Over j.fieldRange ((minpoly F z).map j) := by
    intro k
    rw [coeff_map]
    exact RingHom.mem_fieldRange.mpr ⟨_,rfl⟩
  exact fun he => Polynomial.map_ne_zero (minpoly.ne_zero hm.isIntegral) (ho.eval_trans hr he)

theorem minimal_descend (hm : IsAlgebraic F z)
    (hc : ∀ i, ((minpoly F z).coeff i : L) ∈ E) : IsAlgebraic E z := by
  have ho : Over E ((minpoly F z).map (algebraMap F L)) := by
    intro k
    rw [coeff_map]
    exact hc _
  by_contra ht
  apply Polynomial.map_ne_zero (f := algebraMap F L) (minpoly.ne_zero hm.isIntegral)
  apply ho.eval_trans ht
  rw [eval_map,← aeval_def,minpoly.aeval]

end Ivrii.Formal
