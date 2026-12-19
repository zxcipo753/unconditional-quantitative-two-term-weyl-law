module
public import TwoTermWeylLawLean.R9Ivrii.TracksBounce

/-! ## Realizing the given incoming line with an independent height and jet parameters -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {I K B L M T U : Type} [Field K] [Field B] [Field L] [Field M] [Field T] [Field U]
    [Algebra ℝ K] [Algebra ℝ B] [Algebra ℝ L] [Algebra ℝ M]
    [Algebra (PowerSeries K) T] [Algebra (PowerSeries B) U] [Algebra (PowerSeries B) M]
    [IsScalarTower ℝ (PowerSeries B) M]
    {E : Subfield L} {f : E →+* T} {j : K →ₐ[ℝ] B} {k : T →+* U}
    {n : ℕ} {ψ : L →ₐ[ℝ] M} {δ : U →+* M} {e : Axes n}
    {w : I → L} {z : I ⊕ Unit → B} {p u : Axis n → L}

local notation "ι" => algebraMap (PowerSeries B) M

omit [Algebra ℝ B] [Algebra ℝ L] [Algebra ℝ M] [IsScalarTower ℝ (PowerSeries B) M] in
theorem mapped_point {A D : Fin n → PowerSeries B} {p : Axis n → M} {y : B}
    (ho : offset e p (ι ∘ A) = ι ∘ D) (hy : p (e none) = constantMap M y) :
    ∃ x : Axis n → PowerSeries B, ι ∘ x = p ∧
      offset e (constantCoeff ∘ x) (constantCoeff ∘ A) = constantCoeff ∘ D ∧
      (constantCoeff ∘ x) (e none) = y := by
  let x := foot e D + C y • vector e A
  refine ⟨x,?_,?_,?_⟩
  · funext i
    simp only [x,Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
    rw [show ι (C y) = p (e none) from hy.symm,series_line ho]
  · funext i
    simp [x,offset,side,foot,vector,mul_comm]
  · simp [x,foot,vector]

theorem RayImage.track (h : RayImage K f e p u) (hn : 1 ≤ n) (o : Origin B M)
    (hc : ArcChange j k) (hz : AlgebraicIndependent j.toRingHom.fieldRange z)
    (hd : Displays B (k.comp f) ψ.toRingHom δ)
    (hw : ∀ i, ψ (w i) = constantMap M (z (.inl i)))
    (hy : ψ (p (e none)) = constantMap M (z (.inr ()))) :
    ∃ (r : Axis n → B) (τ : hull (Sum.elim w p) →+* PowerSeries B)
      (A : Fin n → PowerSeries B) (d : M),
      Tracks ψ (Sum.elim w p) (Sum.elim (z ∘ Sum.inl) r) τ ∧
      AlgebraicIndependent ℝ r ∧ FreeDirection (trackedField τ) (constantCoeff ∘ A) ∧
      d ≠ 0 ∧ ψ ∘ u = d • vector e (ι ∘ A) := by
  obtain ⟨h0,a,A,D,hu,hg,ha,hb,ha',hb'⟩ := h
  let A' := map j.toRingHom ∘ A
  let D' := map j.toRingHom ∘ D
  have hs : ψ.toRingHom ∘ a = ι ∘ A' := by
    funext i
    rw [Function.comp_apply,hd.eq _ (ha i),RingHom.comp_apply,ha',hc,hd.series]
    rfl
  have ho : offset e (ψ.toRingHom ∘ p) (ι ∘ A') = ι ∘ D' := by
    rw [← hs,← map_offset]
    funext i
    rw [Function.comp_apply,hd.eq _ (hb i),RingHom.comp_apply,hb',hc,hd.series]
    rfl
  obtain ⟨x,hx,hx',hx0⟩ := mapped_point ho hy
  let r := constantCoeff ∘ x
  have hi (l : Fin n) : AlgebraicIndependent ℝ
      (Sum.elim (others l (constantCoeff ∘ A')) (Sum.elim (z ∘ Sum.inl) r)) := by
    unfold A' D' at hx'
    rw [change_center,change_center] at hx'
    unfold A'
    rw [change_center]
    exact hg.free_center hz hx' hx0 l
  have ht := (hi ⟨0,hn⟩).comp Sum.inr Sum.inr_injective
  have ht' : AlgebraicIndependent ℝ (Sum.elim (z ∘ Sum.inl) r) := ht
  have he (l) : ∃ s : PowerSeries B, ι s = ψ (Sum.elim w p l) ∧
      constantCoeff s = Sum.elim (z ∘ Sum.inl) r l := by
    rcases l with i|i
    · exact ⟨_,(hw i).symm,constantCoeff_C _⟩
    · exact ⟨_,congrFun hx i,rfl⟩
  obtain ⟨τ,hτ⟩ := track_hull o ht' he
  refine ⟨r,τ,A',ψ (u (e none)),hτ,ht'.comp Sum.inr Sum.inr_injective,
    hτ.free (by unfold A'; rw [change_center]; exact (hg.change j).null) hi,
    (map_ne_zero_iff ψ ψ.injective).mpr h0,?_⟩
  rw [← hs]
  funext i
  rw [Function.comp_apply,congrFun hu i,Pi.smul_apply,smul_eq_mul,map_mul,
    show ψ (vector e a i) = _ from map_vector e ψ.toRingHom a i]
  rfl

end Ivrii.Formal.NullArc
