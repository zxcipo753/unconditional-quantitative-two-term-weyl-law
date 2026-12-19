module
public import TwoTermWeylLawLean.R9Ivrii.TaylorJoin
public import TwoTermWeylLawLean.R9Ivrii.DistanceSquare

/-! ## First and second order tests at independent specializations of a chord -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {I J L K : Type} [Field L] [Field K] [Fintype J]

structure ChordTest (v : J → K) (w : I → J → K) : Prop where
  iso : ∑ k, v k ^ 2 = 0 → ∀ i, ∑ k, v k * w i k = 0
  diagonal : (∀ k, v k = 0) → ∃ z : I → K, ∀ i j, ∑ k, w i k * w j k = z i * z j

variable [CharZero K] [Fintype I]
    {D : I → Derivation ℤ L L} {A H : Subfield L}
    {x y : J → L} {u : L}

theorem chord_specialization (f g : L →+* K)
    (ha : DiffClosed D A)
    (hm : ∀ i j, ∀ z ∈ A, D i (D j z) = D j (D i z))
    (hk : H ≤ stationary D)
    (hc : ∀ z ∈ A, (∀ i, D i z = 0) → z ∈ H)
    (he : ∀ b ∈ A, b ∈ H → f b = g b)
    (hx : ∀ k, x k ∈ A) (hy : ∀ k, y k ∈ H)
    (hu : u ∈ generated A (H : Set L)) (hs : u ^ 2 = ∑ k, (x k - y k) ^ 2) :
    ChordTest (fun k => f (x k) - g (y k)) (fun i k => f (D i (x k))) := by
  let S := MvPowerSeries I K
  let _ : IsDomain S := NoZeroDivisors.to_isDomain _
  let M := FractionRing S
  obtain ⟨j,F,hj,hj',hF,hD⟩ := taylor_join f g ha hm hk hc he M
  let s : J → MvPowerSeries I K := fun k => F ⟨_,hx k⟩ - C (g (y k))
  let B := generated A (H : Set L)
  let X : J → B := fun k => ⟨_,le_generated _ _ (hx k)⟩
  let Y : J → B := fun k => ⟨_,generated_mem _ (hy k)⟩
  have hh : (⟨u,hu⟩ : B) ^ 2 = ∑ k, (X k - Y k) ^ 2 := by
    apply B.subtype.injective
    simp only [map_pow,map_sum,map_sub]
    exact hs
  have ht : j ⟨u,hu⟩ ^ 2 = algebraMap _ _ (∑ k, s k ^ 2) := by
    rw [← map_pow,hh,map_sum,map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_pow,map_pow,map_sub,show j (X k) = _ from hj ⟨_,hx k⟩,
      show j (Y k) = _ from hj' ⟨_,hy k⟩]
    unfold s
    rw [map_sub]
  have hv (k) : constantCoeff (s k) = f (x k) - g (y k) := by
    simp only [s,map_sub,hF,constantCoeff_C]
  have hw (i k) : constantCoeff (pderiv i (s k)) = f (D i (x k)) := by
    simp only [s,map_sub,hD,pderiv_C,sub_zero,hF]
  constructor
  · intro h i
    have h0 : ∑ k, constantCoeff (s k) ^ 2 = 0 := by simpa only [hv] using h
    simpa only [hv,hw] using Expansion.iso_test ht h0 i
  · intro h
    simpa only [hw] using Expansion.diagonal_test ht (fun k => (hv k).trans (h k))

end Ivrii.Formal
