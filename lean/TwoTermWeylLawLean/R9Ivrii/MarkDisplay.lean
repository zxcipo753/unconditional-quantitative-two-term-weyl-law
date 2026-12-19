module
public import TwoTermWeylLawLean.R9Ivrii.FreeImage
public import TwoTermWeylLawLean.R9Ivrii.BackwardSupport

/-! ## Descending a series realization of an entire new marking to the enlarged prefix -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {I K L M T : Type} [Field K] [Field L] [Field M] [Field T]
    [Algebra (PowerSeries K) T] [Algebra (PowerSeries K) M]
    {E D : Subfield L} {f : E →+* T} {g : D →+* T} {ψ : L →+* M} {δ : T →+* M}

theorem Displays.restrict (h : Displays K g ψ δ) (he : Extends f g) :
    Displays K f ψ δ := by
  refine ⟨fun x hx => ?_,h.series⟩
  exact (h.eq _ (he.le hx)).trans (congrArg δ (he.eq _ hx))

theorem Displays.enlarge (h : Displays K f ψ δ) (hle : E ≤ D) (hd : D ≤ δ.fieldRange.comap ψ) :
    ∃ g : D →+* T, Extends f g ∧ Displays K g ψ δ := by
  obtain ⟨g,hg⟩ := factor_range (ψ.comp D.subtype) δ.injective
    (fun x => RingHom.mem_fieldRange.mp (hd x.2))
  refine ⟨g,⟨hle,fun x hx => δ.injective ?_⟩,fun x hx => (hg ⟨x,hx⟩).symm,h.series⟩
  exact (hg ⟨x,hle hx⟩).trans (h.eq x hx)

variable {n q : ℕ} {P : Path n} {c : Vars n → R n}
    [Algebra ℝ K] [Algebra ℝ L] [Algebra ℝ M] [Algebra (R n) L]
    {φ : L →ₐ[ℝ] M} {w : I → L} {z : I → K} {τ : hull w →+* PowerSeries K}

theorem Tracks.enlarge (ht : Tracks φ w z τ) {f : cut L c P q →+* T}
    (h : Displays K f φ.toRingHom δ)
    (hp : CoordsIn (algebraMap (R n) L) (hull w) (P.p (q+1)))
    (hj : ∀ is, algebraMap (R n) L ((P.graph q).jet (P.p (q+1)) is) ∈ hull w) :
    ∃ g : cut L c P (q+1) →+* T, Extends f g ∧ Displays K g φ.toRingHom δ := by
  have hle : hull w ≤ δ.fieldRange.comap φ.toRingHom := by
    intro x hx
    exact RingHom.mem_fieldRange.mpr ⟨_,(h.series _).trans (ht.eq ⟨x,hx⟩)⟩
  apply h.enlarge (D := cut L c P (q+1)) (fun _ hx => path_mono ℝ (algebraMap (R n) L) c (Nat.le_succ q) hx)
  rw [cut,path_succ]
  apply generated_le
  · intro x hx
    exact RingHom.mem_fieldRange.mpr ⟨_,(h.eq x hx).symm⟩
  rintro _ (⟨i,rfl⟩|⟨is,rfl⟩)
  · exact hle (hp i)
  · exact hle (hj is)

end Ivrii.Formal.NullArc
