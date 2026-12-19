module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.SeriesPoint

/-! # Differential specialization retaining finitely many nonvanishing tests -/
@[expose] public section
noncomputable section
open Set MvPowerSeries
namespace Ivrii.AppendixA.Diff
open Formal
variable {σ K : Type} [Field K]

theorem realize [Fintype σ] [CharZero K] [IsDomain (Series σ K)]
    (L : Type) [Field L] [CharZero L] [Algebra (Series σ K) L] [IsFractionRing (Series σ K) L]
    (hp : FinitePoints L) {s : Set (Series σ K)} (hs : s.Finite) :
    ∃ T : Realization σ K, ∃ h : s ⊆ T.B, ∀ x, ∀ hx : x ∈ s, x ≠ 0 →
      constantCoeff (T.m ⟨x,h hx⟩) ≠ 0 := by
  let ι := algebraMap (Series σ K) L
  obtain ⟨D,hD,hd⟩ := derivs (σ := σ) (K := K) L
  obtain ⟨B,hB,⟨t⟩⟩ := hD.finite_point hp ((hs.image ι).union
    (hs.image (fun x => (ι x)⁻¹)))
  let A := B.comap ι
  let f : A →+* B := (ι.comp A.subtype).codRestrict B fun x => x.2
  have hc (i) (x) (hx : x ∈ A) : pderiv i x ∈ A := by
    change ι _ ∈ B
    rw [show ι (pderiv i x) = D i (ι x) from (hd i x).symm]
    exact t.closed i _ hx
  have he (i) (x : A) : pderiv i (t.map (f x)) = t.map (f ⟨pderiv i x.val,hc i _ x.2⟩) :=
    (t.deriv i (f x)).trans (congrArg t.map (Subtype.ext (hd i x)))
  have ha : s ⊆ A := fun x hx => hB (.inl ⟨x,hx,rfl⟩)
  refine ⟨⟨A,t.map.comp f,hc,he⟩,ha,?_⟩
  intro x hx hn
  let b : B := ⟨(ι x)⁻¹,hB (.inr ⟨x,hx,rfl⟩)⟩
  have hu : f ⟨x,ha hx⟩ * b = 1 := Subtype.ext (mul_inv_cancel₀
    ((map_ne_zero_iff ι (IsFractionRing.injective _ L)).mpr hn))
  have hv := congrArg (constantCoeff.comp t.map) hu
  rw [map_mul,map_one] at hv
  exact left_ne_zero_of_mul (hv.trans_ne one_ne_zero)

end Ivrii.AppendixA.Diff
