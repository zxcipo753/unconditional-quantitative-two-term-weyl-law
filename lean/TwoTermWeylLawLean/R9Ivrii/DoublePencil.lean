module
public import TwoTermWeylLawLean.R9Ivrii.PencilBounce

/-! ## Simultaneous incoming and outgoing arcs at a completely unrestricted mirror -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K M : Type} [Field K] [Field M] [Algebra ℝ K]
    [Algebra (PowerSeries K) M] {T : Subfield K} {e : Axes n}
    {z w : Axis n → K} {u v : Axis n → M} {A : Fin n → PowerSeries K} {d : M}

theorem double_pencil (h : FreeDirection T (constantCoeff ∘ A))
    (hR : ∀ r, algebraMap ℝ K r ∈ T) (hr : ∀ x : T, x ^ 2 ≠ -1)
    (hm : ∀ i, z i ∈ T) (hz : FullPosition z)
    (hw : ∀ i, w i ∈ T) (hn : w ⬝ᵥ w ≠ 0)
    (hd : d ≠ 0) (hu : u = d • vector e (algebraMap (PowerSeries K) M ∘ A))
    (hb : bounce (constantMap M ∘ w) u = constantMap M (w ⬝ᵥ w) • v) :
    Realizes K e (constantMap M ∘ z) u ∧ Realizes K e (constantMap M ∘ z) v := by
  obtain ⟨B,s,hs,hB,hg⟩ := h.normalize hr hw hn e (A := A) rfl
  have ht := map_projective (algebraMap (PowerSeries K) M) hB
  let f := constantMap (K := K) M
  have hn' : f (w ⬝ᵥ w) ≠ 0 := (map_ne_zero_iff f f.injective).mpr hn
  have hs' : algebraMap (PowerSeries K) M s ≠ 0 := (hs.map _).ne_zero
  change bounce (f ∘ w) _ = _ at ht
  rw [hu,bounce_smul,ht] at hb
  refine ⟨fixed_point_line (h.pencil hR hr hm hz e) hd hu,
    fixed_point_line (hg.pencil hR hr hm hz e)
      (mul_ne_zero (inv_ne_zero hn') (mul_ne_zero hd hs')) ?_⟩
  rw [mul_smul,mul_smul,hb,inv_smul_smul₀ hn']

end Ivrii.Formal.NullArc
