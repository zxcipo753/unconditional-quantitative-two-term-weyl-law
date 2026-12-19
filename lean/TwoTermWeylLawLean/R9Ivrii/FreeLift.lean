module
public import TwoTermWeylLawLean.R9Ivrii.HullTransport
public import TwoTermWeylLawLean.R9Ivrii.PencilBounce

/-! ## A series embedding of the entire individual algebraic span at a free contact -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {I K L M : Type} [Field K] [Field L] [Field M] [Algebra ℝ K] [Algebra ℝ L]
    [Algebra ℝ M] [Algebra (PowerSeries K) M] [IsScalarTower ℝ (PowerSeries K) M]
    {u : I → L} {v : I → K} {ψ : L →ₐ[ℝ] M}

structure Tracks (ψ : L →ₐ[ℝ] M) (u : I → L) (v : I → K)
    (τ : hull u →+* PowerSeries K) : Prop where
  eq : ∀ x : hull u, algebraMap (PowerSeries K) M (τ x) = ψ x
  real : ∀ r, constantCoeff (τ ⟨_,real_hull u r⟩) = algebraMap ℝ K r
  point : ∀ i, constantCoeff (τ ⟨_,in_hull u i⟩) = v i

theorem track_hull (o : Origin K M) (hi : AlgebraicIndependent ℝ v)
    (hu : ∀ i, ∃ s : PowerSeries K, algebraMap (PowerSeries K) M s = ψ (u i) ∧
      constantCoeff s = v i) : ∃ τ, Tracks ψ u v τ := by
  have hs := hull_of_residues o (u := ψ ∘ u) hu hi
  obtain ⟨τ,hτ⟩ := factor_range (ψ.toRingHom.comp (hull u).subtype) o.inj
    (fun x => hs _ (hull_image ψ x.2))
  refine ⟨τ,hτ,fun r => ?_,fun i => ?_⟩
  · have he : τ ⟨_,real_hull u r⟩ = algebraMap ℝ (PowerSeries K) r := by
      apply o.inj
      exact (hτ _).trans ((ψ.commutes r).trans (IsScalarTower.algebraMap_apply ℝ (PowerSeries K) M r))
    rw [he,coeff_real]
  · obtain ⟨s,he,hc⟩ := hu i
    have h : τ ⟨_,in_hull u i⟩ = s := o.inj ((hτ _).trans he.symm)
    rw [h,hc]

variable {τ : hull u →+* PowerSeries K} {n : ℕ} {a : Fin n → K}

def trackedField (τ : hull u →+* PowerSeries K) : Subfield K :=
  (constantCoeff.comp τ).fieldRange

omit [IsScalarTower ℝ (PowerSeries K) M] in
theorem Tracks.free (h : Tracks ψ u v τ) (ha : cone a = 0)
    (hi : ∀ r, AlgebraicIndependent ℝ (Sum.elim (others r a) v)) :
    FreeDirection (trackedField τ) a := by
  obtain ⟨hle,hge⟩ := hull_representative (f := constantCoeff.comp τ) h.real h.point
  exact ⟨ha,fun r => independent_over (hi r) hle hge⟩

omit [Algebra ℝ K] in
theorem tracked_real (hr : ∀ x : L, x ^ 2 ≠ -1) (τ : hull u →+* PowerSeries K)
    (x : trackedField τ) : x ^ 2 ≠ -1 := by
  let f := constantCoeff.comp τ
  obtain ⟨z,hz⟩ := RingHom.mem_fieldRange.mp x.2
  intro h
  have hh : f z ^ 2 = -1 := by rw [show f z = (x : K) from hz]; exact congrArg Subtype.val h
  have ht : z ^ 2 = -1 := f.injective (by rw [map_pow,hh,map_neg,map_one])
  exact hr z (congrArg Subtype.val ht)

end Ivrii.Formal.NullArc
