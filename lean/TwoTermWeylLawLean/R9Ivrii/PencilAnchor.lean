module
public import TwoTermWeylLawLean.R9Ivrii.DoublePencil
public import TwoTermWeylLawLean.R9Ivrii.BackwardSupport

/-! ## Starting an arc in the middle of a signed word -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n q i : ℕ} {K M : Type} [Field K] [Field M] [Algebra ℝ K] [Algebra ℝ M]
    [Algebra (PowerSeries K) M] {o : Origin K M}
    {φ : R n →ₐ[ℝ] M} {e : Axes n} {P : Path n}

structure Anchor (o : Origin K M) (φ : R n →ₐ[ℝ] M) (e : Axes n) (P : Path n) (i : ℕ) : Prop where
  enter : Realizes K e (φ ∘ P.p (i+1)) (φ ∘ P.u i)
  leave : Realizes K e (φ ∘ P.p (i+1)) (φ ∘ P.u (i+1))
  point : CoordsIn φ.toRingHom (fractions o) (P.p (i+1))
  normal : CoordsIn φ.toRingHom (fractions o) ((P.graph i).normal (P.p (i+1)))
  scale_outside : ∃ x, x ∉ fractions o ∧ Scaled φ.toRingHom (fractions o) x (P.u i)

theorem Anchor.previous (h : Valid q P) (hi : i < q) (ha : Anchor o φ e P i) :
    Realizes K e (φ ∘ P.p i) (φ ∘ P.u i) := by
  have he : φ ∘ P.p (i+1) + (-φ (P.travel i)) • (φ ∘ P.u i) = φ ∘ P.p i := by
    rw [h.line i hi]
    funext j
    simp
  rw [← he]
  exact ha.enter.shift _

theorem Anchor.unwind (h : Valid q P) (hi : i < q) (ha : Anchor o φ e P i)
    (inj : Function.Injective φ) (hs : Supports φ.toRingHom (fractions o) P i) :
    ∃ x, x ∉ fractions o ∧ Scaled φ.toRingHom (fractions o) x (P.u 0) ∧
      Anchored φ.toRingHom (fractions o) (P.p 0) (P.u 0) := by
  obtain ⟨x,hx,hu⟩ := ha.scale_outside
  have hne : x ≠ 0 := fun he => hx (he.symm ▸ Subfield.zero_mem _)
  have hp : Anchored φ.toRingHom (fractions o) (P.p i) (P.u i) :=
    ⟨P.travel i,by rw [← h.line i hi]; exact ha.point⟩
  exact ⟨x,hx,hs.unwind (h.prefix hi.le) inj hne hu hp⟩

theorem supports_from_back {T : Subfield M}
    (hs : Supports φ.toRingHom T (P.back q) q) : Supports φ.toRingHom T P q := by
  have hh (j) (hj : j < q) : CoordsIn φ.toRingHom T ((P.graph j).normal (P.p (j+1))) ∧
      φ.toRingHom ((P.graph j).normal (P.p (j+1)) ⬝ᵥ P.p (j+1)) ∈ T := by
    have ht : q-(j+1) < q := by omega
    have h1 := hs.normals _ ht
    have h2 := hs.offsets _ ht
    rw [P.back_contact ht] at h1 h2
    simp only [Path.back,show q-(q-(j+1)+1) = j by omega] at h1 h2
    exact ⟨h1,h2⟩
  exact ⟨hs.constants,fun j hj => (hh j hj).1,fun j hj => (hh j hj).2⟩

end Ivrii.Formal.NullArc
