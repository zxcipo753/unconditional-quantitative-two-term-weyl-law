module
public import TwoTermWeylLawLean.R9Ivrii.MovingPencil

/-! ## The free reflection specializes without degenerating the tangent hyperplane -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {I K L M : Type} [Field K] [Field L] [Field M] [Algebra ℝ K] [Algebra ℝ L]
    [Algebra ℝ M] [Algebra (PowerSeries K) M]
    {n : ℕ} {ψ : L →ₐ[ℝ] M} {e : Axes n} {w : I → L} {z : I → K}
    {τ : hull w →+* PowerSeries K} {p N u v : Axis n → L} {A : Fin n → PowerSeries K}

local notation "ι" => algebraMap (PowerSeries K) M

theorem Tracks.bounce (h : Tracks ψ w z τ) (hr : ∀ x : L, x ^ 2 ≠ -1)
    (hf : FreeDirection (trackedField τ) (constantCoeff ∘ A))
    (hp : ∀ i, p i ∈ hull w) (hn : ∀ i, N i ∈ hull w)
    (hi : AlgebraicIndependent ℝ (fun i => constantCoeff (τ ⟨_,hp i⟩)))
    (hw : N ⬝ᵥ N ≠ 0) (hb : NullArc.bounce N u = (N ⬝ᵥ N) • v)
    {d : M} (hd : d ≠ 0) (hu : ψ ∘ u = d • vector e (ι ∘ A)) :
    Realizes K e (ψ ∘ p) (ψ ∘ v) := by
  let x : Axis n → hull w := fun i => ⟨_,hp i⟩
  let y : Axis n → hull w := fun i => ⟨_,hn i⟩
  let f := constantCoeff.comp τ
  have hm (a : hull w) : f a ∈ trackedField τ := RingHom.mem_fieldRange.mpr ⟨a,rfl⟩
  have hx : ι ∘ (τ ∘ x) = ψ ∘ p := funext fun i => h.eq (x i)
  have hy : ι ∘ (τ ∘ y) = ψ ∘ N := funext fun i => h.eq (y i)
  have hne : y ⬝ᵥ y ≠ 0 := by
    intro he
    apply hw
    change ((hull w).subtype ∘ y) ⬝ᵥ ((hull w).subtype ∘ y) = 0
    rw [← RingHom.map_dotProduct,he,map_zero]
  have hne' : (f ∘ y) ⬝ᵥ (f ∘ y) ≠ 0 := by
    rw [← RingHom.map_dotProduct]
    exact (map_ne_zero_iff f f.injective).mpr hne
  have hR (r) : algebraMap ℝ K r ∈ trackedField τ :=
    RingHom.mem_fieldRange.mpr ⟨_,h.real r⟩
  have hl : ψ (N ⬝ᵥ N) ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr hw
  rw [← hx]
  refine moving_pencil (N := τ ∘ y) (X := τ ∘ x) hf hR (tracked_real hr τ)
    (fun i => hm (x i)) hi (fun i => hm (y i)) hne' hd hu hl ?_
  rw [hy]
  change NullArc.bounce (ψ.toRingHom ∘ N) (ψ.toRingHom ∘ u) = _
  rw [← map_bounce,hb]
  funext i
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul]
  rfl

theorem Tracks.outgoing {w : I → L} {z : I → K} {r : Axis n → K}
    {τ : hull (Sum.elim w p) →+* PowerSeries K}
    (h : Tracks ψ (Sum.elim w p) (Sum.elim z r) τ) (hr : ∀ x : L, x ^ 2 ≠ -1)
    (hf : FreeDirection (trackedField τ) (constantCoeff ∘ A))
    (hn : ∀ i, N i ∈ hull (Sum.elim w p)) (hi : AlgebraicIndependent ℝ r)
    (hw : N ⬝ᵥ N ≠ 0) (hb : NullArc.bounce N u = (N ⬝ᵥ N) • v)
    {d : M} (hd : d ≠ 0) (hu : ψ ∘ u = d • vector e (ι ∘ A)) :
    Realizes K e (ψ ∘ p) (ψ ∘ v) := by
  apply h.bounce hr hf (fun i => in_hull (Sum.elim w p) (.inr i)) hn _ hw hb hd hu
  have he : (fun i => constantCoeff (τ ⟨_,in_hull (Sum.elim w p) (.inr i)⟩)) = r :=
    funext fun i => h.point (.inr i)
  rwa [he]

end Ivrii.Formal.NullArc
