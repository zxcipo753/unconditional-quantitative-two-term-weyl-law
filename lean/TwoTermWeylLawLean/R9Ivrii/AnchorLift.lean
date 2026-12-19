module
public import TwoTermWeylLawLean.R9Ivrii.AnchoredWord

/-! ## The orientation obstruction for a pencil lifted from a fixed mark -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n i q : ℕ} {K M : Type} [Field K] [Field M] [Algebra ℝ K] [Algebra ℝ M]
    [Algebra (PowerSeries K) M] {o : Origin K M} {e : Axes n} {c : Vars n → R n}
    {P : Path n} {p u : V n} {φ : R n →ₐ[ℝ] M} {τ : R n →ₐ[ℝ] K}
    {a : Fin n → K} {T : Subfield K}

omit [Algebra ℝ K] in
theorem lift_direction (inj : Function.Injective φ)
    (he : MvPowerSeries.constantCoeff (u (e none)) ≠ 0)
    (hc : ∀ j, u (e (some j)) = c (.inl j) * u (e none))
    {A : Fin n → PowerSeries K} (hs : ∀ j, φ (c (.inl j)) = algebraMap (PowerSeries K) M (A j)) :
    φ (u (e none)) ≠ 0 ∧ φ ∘ u = φ (u (e none)) • vector e (algebraMap (PowerSeries K) M ∘ A) := by
  constructor
  · apply (map_ne_zero_iff φ inj).mpr
    exact fun h => he (by rw [h,map_zero])
  · funext j
    obtain ⟨_|l,rfl⟩ := e.surjective j
    · simp [vector]
    · simp [vector,hc,hs,mul_comm]

theorem scale_obstruction (o : Origin K M) (inj : Function.Injective φ)
    (he : MvPowerSeries.constantCoeff (u (e none)) ≠ 0)
    (hc : ∀ j, u (e (some j)) = c (.inl j) * u (e none)) (hu : u ⬝ᵥ u = 1)
    {b : Fin n → K} (hg : Generic a b) (r : Fin n)
    (hs : ∀ j, φ (c (.inl j)) = algebraMap (PowerSeries K) M (perturb r a j)) :
    ∃ x, x ∉ fractions o ∧ Scaled φ.toRingHom (fractions o) x u := by
  obtain ⟨h0,h1⟩ := energy_simple r hg
  have hs' (j) : φ.toRingHom (c (.inl j)) = algebraMap (PowerSeries K) M (perturb r a j) := hs j
  refine ⟨scale φ.toRingHom u e,square_exclusion o h0 h1 ?_,?_⟩
  · rw [scale_square (ι := φ.toRingHom) inj he hc hu,energy,map_add,map_one,map_sum]
    simp only [map_pow,hs']
  · obtain ⟨h2,h3⟩ := scale_components (ι := φ.toRingHom) inj he hc
    intro j
    obtain ⟨_|l,rfl⟩ := e.surjective j
    · rw [h2]
      exact Subfield.one_mem _
    · rw [h3,hs']
      exact in_fractions o _


theorem lift_bounce (h : Valid q P) (hi : i < q) (inj : Function.Injective τ)
    (hw : ∀ j, φ ((P.graph i).normal (P.p (i+1)) j) =
      constantMap M (τ ((P.graph i).normal (P.p (i+1)) j))) :
    let w := τ ∘ (P.graph i).normal (P.p (i+1))
    w ⬝ᵥ w ≠ 0 ∧ bounce (constantMap M ∘ w) (φ ∘ P.u i) =
      constantMap M (w ⬝ᵥ w) • (φ ∘ P.u (i+1)) := by
  let N := (P.graph i).normal (P.p (i+1))
  have hb : bounce N (P.u i) = (N ⬝ᵥ N) • P.u (i+1) := by
    have ht : (N ⬝ᵥ N) • (P.u i - P.u (i+1)) = (2 * (P.u i ⬝ᵥ N)) • N := h.reflection i hi
    rw [bounce,dotProduct_comm N (P.u i),← ht,smul_sub,sub_sub_cancel]
  intro w
  have he : φ.toRingHom ∘ N = constantMap M ∘ w := funext hw
  constructor
  · change τ.toRingHom ∘ N ⬝ᵥ τ.toRingHom ∘ N ≠ 0
    rw [← RingHom.map_dotProduct]
    exact (map_ne_zero_iff τ inj).mpr (normal_sq_ne h hi)
  · rw [RingHom.map_dotProduct,← he,← RingHom.map_dotProduct]
    change bounce (φ.toRingHom ∘ N) (φ.toRingHom ∘ P.u i) = _
    rw [← map_bounce,hb]
    funext j
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul]
    rfl

end Ivrii.Formal.NullArc
