module
public import TwoTermWeylLawLean.R9Ivrii.ImageHeight

/-! ## A lifted algebraic contact carries the actual reflected line to the next cut -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n i q : ℕ} {P : Path n} {F : MvPolynomial (Axis n) ℝ}
    {K L T : Type} [Field K] [Field L] [Field T] [Algebra ℝ K] [Algebra ℝ L]
    [Algebra (PowerSeries K) T] {E : Subfield L} {f : E →+* T} {e : Axes n}
    {ρ : R n →ₐ[ℝ] L}

theorem incoming_transverse (h : Valid q P) (hi : i < q) (hin : Function.Injective ρ)
    (hz : MvPolynomial.aeval (P.p (i+1)) F = 0)
    (hd : gradient F (P.p (i+1)) ≠ 0) :
    gradient F (ρ ∘ P.p (i+1)) ⬝ᵥ ρ ∘ P.u i ≠ 0 := by
  obtain ⟨k,hk,he⟩ := gradient_normal h hi hz hd
  have hc : ∀ r, ρ.toRingHom (algebraMap ℝ (R n) r) = algebraMap ℝ L r := ρ.commutes
  change gradient F (ρ.toRingHom ∘ P.p (i+1)) ⬝ᵥ ρ.toRingHom ∘ P.u i ≠ 0
  rw [← map_gradient hc,← RingHom.map_dotProduct,he,smul_dotProduct,smul_eq_mul,
    dotProduct_comm]
  apply (map_ne_zero_iff ρ.toRingHom hin).mpr
  exact mul_ne_zero hk fun he' => h.transverse i hi (by rw [he',map_zero])

variable [IsFractionRing (PowerSeries K) T] [IsAlgClosed K]

theorem RayImage.reflect (ha : RayImage K f e (ρ ∘ P.p (i+1)) (ρ ∘ P.u i))
    (hf : OverReals K f) (hn : 1 ≤ n) (h : Valid q P) (hi : i < q)
    (hin : Function.Injective ρ) (hz : MvPolynomial.aeval (P.p (i+1)) F = 0)
    (hd : gradient F (P.p (i+1)) ≠ 0) (hp : CoordsIn ρ.toRingHom E (P.p (i+1)))
    {x : L} (hx : x ≠ 0) (hs : Scaled ρ.toRingHom E x (P.u (i+1)))
    {y : PowerSeries K} (hy : f ⟨_,hp (e none)⟩ = algebraMap (PowerSeries K) T y) :
    RayImage K f e (ρ ∘ P.p (i+1)) (ρ ∘ P.u (i+1)) := by
  obtain ⟨M,hm,hS,hR,ht,o,ψ,j,hj⟩ := hf.display
  let φ := ψ.comp ρ
  have inj : Function.Injective φ := ψ.injective.comp hin
  have hr : Realizes K e (φ ∘ P.p (i+1)) (φ ∘ P.u i) := ha.realizes hj
  have he : algebraMap (PowerSeries K) M y = (φ ∘ P.p (i+1)) (e none) :=
    ((hj.eq _ (hp (e none))).trans ((congrArg j hy).trans (hj.series _))).symm
  obtain ⟨hz',hw,hb⟩ := embedded_reflection h hi inj hz hd
  have hv := (hr.with_height o hn he hz' (phase_position_real inj _) hw hb).1
  exact hj.descend hv hp hx hs

end Ivrii.Formal.NullArc
