module
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import TwoTermWeylLawLean.R9Ivrii.FamilyJoin
public import TwoTermWeylLawLean.R9Ivrii.FieldExpansion
public import TwoTermWeylLawLean.R9Ivrii.SeriesDifferential
public import TwoTermWeylLawLean.R9Ivrii.ConjugateDerivatives

/-! ## Moving one field while fixing the other

The independent field maps to constants. The differential field is
expanded at an arbitrary specialization agreeing on the common constants. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {I L K : Type} [Field L] [Field K] [CharZero K] [Fintype I]
    {D : I → Derivation ℤ L L} {A H : Subfield L}

theorem taylor_join (f g : L →+* K)
    (ha : DiffClosed D A)
    (hm : ∀ i j, ∀ z ∈ A, D i (D j z) = D j (D i z))
    (hk : H ≤ stationary D)
    (hc : ∀ z ∈ A, (∀ i, D i z = 0) → z ∈ H)
    (he : ∀ x ∈ A, x ∈ H → f x = g x)
    (M : Type) [Field M] [Algebra (MvPowerSeries I K) M]
    [IsFractionRing (MvPowerSeries I K) M] :
    ∃ (j : generated A (H : Set L) →+* M) (F : A →+* MvPowerSeries I K),
      (∀ r : A, j ⟨r,le_generated _ _ r.2⟩ = algebraMap _ _ (F r)) ∧
      (∀ r : H, j ⟨r,generated_mem _ r.2⟩ =
        algebraMap (MvPowerSeries I K) M (C (g r))) ∧
      (∀ r : A, constantCoeff (F r) = f r) ∧
      ∀ i, ∀ r : A, pderiv i (F r) = F ⟨_,ha i _ r.2⟩ := by
  choose B hB using fun i => restrict_derivation (D i) (ha i)
  have hcom : CommuteFamily B B := by
    intro i j x
    apply Subtype.ext
    rw [hB,hB,hB,hB,hm i j _ x.2]
  let F := Expansion.embed (f.comp A.subtype) hcom
  have hF (i) (r : A) : pderiv i (F r) = F ⟨_,ha i _ r.2⟩ := by
    rw [show pderiv i (F r) = F (B i r) from Expansion.equation _ _ _ _]
    exact congrArg F (Subtype.ext (hB i r))
  let b := algebraMap (MvPowerSeries I K) M
  let δ (i : I) : Derivation ℤ (MvPowerSeries I K) (MvPowerSeries I K) :=
    Derivation.mk' (pderiv i).toLinearMap.toAddMonoidHom.toIntLinearMap
      (fun _ _ => (pderiv i).leibniz _ _)
  let _ : IsDomain (MvPowerSeries I K) := NoZeroDivisors.to_isDomain _
  choose d hd using fun i => Transport.fraction_extension M (δ i)
  have hδ (i) (x) : d i (b x) = b (pderiv i x) := hd i x
  have hf (i) (r : A) : ∃ h : D i r.val ∈ A,
      d i ((b.comp F) r) = b.comp F ⟨_,h⟩ := by
    refine ⟨ha i _ r.2,?_⟩
    rw [RingHom.comp_apply,hδ,hF,RingHom.comp_apply]
  let G := b.comp (C.comp g)
  have hg (z) (_ : z ∈ H) (i : I) : d i (G z) = 0 := by
    change d i (b (C (g z))) = 0
    rw [hδ,pderiv_C,map_zero]
  have hh (r : A) (hr : (r : L) ∈ H) : b.comp F r = G r := by
    have h0 : ∀ i, B i r = 0 := fun i => Subtype.ext ((hB i r).trans (hk hr i))
    change b (Expansion.series B (f.comp A.subtype) r) = b (C (g r))
    rw [Expansion.stationary _ hcom h0]
    exact congrArg (fun x => b (C x)) (he _ r.2 hr)
  obtain ⟨j,hj,hj'⟩ := family_join hf hk hc hg hh
  exact ⟨j,F,hj,hj',fun x => Expansion.value _ _ x,hF⟩

end Ivrii.Formal
