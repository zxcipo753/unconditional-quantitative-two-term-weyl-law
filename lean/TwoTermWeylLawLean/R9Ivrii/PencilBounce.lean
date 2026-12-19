module
public import TwoTermWeylLawLean.R9Ivrii.PencilEmbedding

/-! ## Reflection at a prescribed position held constant along the pencil -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K M : Type} [Field K] [Field M] {T : Subfield K} {e : Axes n}
    {z w : Axis n → K} {a : Fin n → K}

theorem FreeDirection.reflected_ne (h : FreeDirection T a) (hr : ∀ x : T, x ^ 2 ≠ -1)
    (hm : ∀ i, w i ∈ T) (hn : w ⬝ᵥ w ≠ 0) (e : Axes n) (j : Axis n) :
    bounce w (vector e a) j ≠ 0 := by
  let v : Axis n → K := Pi.single j 1
  have hv (i) : v i ∈ T := by
    simp only [v,Pi.single_apply]
    split <;> simp
  have hne : v ≠ 0 := fun he => one_ne_zero (by simpa [v] using congrFun he j : (1 : K) = 0)
  have ht := avoids e h.null h.free hr (bounce_mem hm hv) (bounce_ne hn hne)
  rwa [bounce_symm,single_dotProduct,one_mul] at ht

theorem FreeDirection.normalize (h : FreeDirection T a) (hr : ∀ x : T, x ^ 2 ≠ -1)
    (hm : ∀ i, w i ∈ T) (hn : w ⬝ᵥ w ≠ 0) (e : Axes n) {A : Fin n → PowerSeries K}
    (ha : constantCoeff ∘ A = a) :
    ∃ (B : Fin n → PowerSeries K) (s : PowerSeries K), IsUnit s ∧
      bounce (C ∘ w) (vector e A) = s • vector e B ∧
      FreeDirection T (constantCoeff ∘ B) := by
  let v := bounce (C ∘ w) (vector e A)
  have hw : constantCoeff ∘ (C ∘ w) = w := funext fun i => constantCoeff_C _
  have hs : IsUnit (v (e none)) := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    change (constantCoeff ∘ bounce (C ∘ w) (vector e A)) (e none) ≠ 0
    rw [map_bounce,hw,show constantCoeff ∘ vector e A = vector e (constantCoeff ∘ A)
      from funext (map_vector e _ _),ha]
    exact h.reflected_ne hr hm hn e _
  obtain ⟨B,hB⟩ := NullArc.normalize hs
  have ht := map_projective constantCoeff hB
  rw [hw,ha] at ht
  exact ⟨B,_,hs,hB,h.reflection hm hn (isUnit_iff_constantCoeff.mp hs).ne_zero ht⟩

variable [Algebra ℝ K] [Algebra (PowerSeries K) M]

theorem fixed_point_line {A : Fin n → PowerSeries K}
    (hg : Generic (constantCoeff ∘ A) (offset e z (constantCoeff ∘ A)))
    {v : Axis n → M} {d : M} (hd : d ≠ 0)
    (hv : v = d • vector e (algebraMap (PowerSeries K) M ∘ A)) :
    Realizes K e (constantMap M ∘ z) v := by
  refine ⟨A,offset e (C ∘ z) A,?_,?_,d,hd,hv⟩
  · rwa [map_offset,show constantCoeff ∘ (C ∘ z) = z from funext fun i => constantCoeff_C _]
  · rw [map_offset]
    rfl

end Ivrii.Formal.NullArc
