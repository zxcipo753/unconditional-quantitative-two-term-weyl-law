module
public import TwoTermWeylLawLean.R9Ivrii.FreeLift

/-! ## Reflection with a freely varying contact and normal in the series ring -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K M : Type} [Field K] [Field M] {T : Subfield K} {e : Axes n}
    {N X : Axis n → PowerSeries K} {u v : Axis n → M} {A : Fin n → PowerSeries K} {d : M}

theorem FreeDirection.moving (h : FreeDirection T (constantCoeff ∘ A))
    (hr : ∀ x : T, x ^ 2 ≠ -1) (hm : ∀ i, constantCoeff (N i) ∈ T)
    (hn : (constantCoeff ∘ N) ⬝ᵥ (constantCoeff ∘ N) ≠ 0) (e : Axes n) :
    ∃ (B : Fin n → PowerSeries K) (s : PowerSeries K), IsUnit s ∧
      bounce N (vector e A) = s • vector e B ∧ FreeDirection T (constantCoeff ∘ B) := by
  let a := bounce N (vector e A)
  have hs : IsUnit (a (e none)) := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    change (constantCoeff ∘ bounce N (vector e A)) (e none) ≠ 0
    rw [map_bounce,show constantCoeff ∘ vector e A = vector e (constantCoeff ∘ A)
      from funext (map_vector e _ _)]
    exact h.reflected_ne hr (w := constantCoeff ∘ N) hm hn e _
  obtain ⟨B,hB⟩ := NullArc.normalize hs
  have ht := map_projective constantCoeff hB
  have hne : constantCoeff (a (e none)) ≠ 0 := (isUnit_iff_constantCoeff.mp hs).ne_zero
  have hg := h.reflection (w := constantCoeff ∘ N) (s := constantCoeff (a (e none)))
    (e := e) (b := constantCoeff ∘ B) hm hn hne ht
  exact ⟨B,_,hs,hB,hg⟩

variable [Algebra ℝ K] [Algebra (PowerSeries K) M]
local notation "ι" => algebraMap (PowerSeries K) M

theorem moving_pencil (h : FreeDirection T (constantCoeff ∘ A))
    (hR : ∀ r, algebraMap ℝ K r ∈ T) (hr : ∀ x : T, x ^ 2 ≠ -1)
    (hm : ∀ i, constantCoeff (X i) ∈ T)
    (hz : AlgebraicIndependent ℝ (constantCoeff ∘ X))
    (hw : ∀ i, constantCoeff (N i) ∈ T)
    (hn : (constantCoeff ∘ N) ⬝ᵥ (constantCoeff ∘ N) ≠ 0)
    (hd : d ≠ 0) (hu : u = d • vector e (ι ∘ A))
    {l : M} (hl : l ≠ 0) (hb : bounce (ι ∘ N) u = l • v) :
    Realizes K e (ι ∘ X) v := by
  obtain ⟨B,s,hs,hB,hg⟩ := h.moving (N := N) hr hw hn e
  have ht := map_projective ι hB
  have hh : Generic (constantCoeff ∘ B) (offset e (constantCoeff ∘ X) (constantCoeff ∘ B)) :=
    ⟨hg.null,fun r => free_position_pencil e hg.null
      (independent_over_real hR hm hz (hg.free r))⟩
  rw [hu,bounce_smul,ht] at hb
  refine ⟨B,offset e X B,by rwa [map_offset],by rw [map_offset],
    l⁻¹ * (d * ι s),mul_ne_zero (inv_ne_zero hl) (mul_ne_zero hd (hs.map _).ne_zero),?_⟩
  rw [mul_smul,mul_smul,hb,inv_smul_smul₀ hl]

end Ivrii.Formal.NullArc
