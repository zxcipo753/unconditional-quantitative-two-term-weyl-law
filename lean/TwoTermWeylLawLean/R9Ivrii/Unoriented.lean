module
public import TwoTermWeylLawLean.R9Ivrii.MarkedCut

/-! ## The missing square root persists under compatible changes of embedding -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {L T : Type} [Field L] [Field T] {E D : Subfield L}
    {f : E →+* T} {g : D →+* T} {x : L}

def Unoriented (f : E →+* T) (x : L) : Prop :=
  ∃ h : x ^ 2 ∈ E, ∀ t : T, t ^ 2 ≠ f ⟨_,h⟩

theorem Unoriented.exclude (h : Unoriented f x) : x ∉ E := by
  intro hm
  obtain ⟨_,ht⟩ := h
  exact ht (f ⟨x,hm⟩) (map_pow f ⟨x,hm⟩ 2).symm

theorem Unoriented.extend (h : Unoriented f x) (he : Extends f g) : Unoriented g x := by
  obtain ⟨hm,ht⟩ := h
  exact ⟨he.le hm,fun t => (ht t).trans_eq (he.eq _ hm).symm⟩

variable {K : Type} [Field K] [Algebra (PowerSeries K) T]
    [IsFractionRing (PowerSeries K) T] {s : PowerSeries K}

theorem series_nonsquare (h0 : constantCoeff s = 0) (h1 : coeff 1 s ≠ 0)
    (t : T) : t ^ 2 ≠ algebraMap (PowerSeries K) T s := by
  intro he
  have hi : IsIntegral (PowerSeries K) (t ^ 2) := he.symm ▸ isIntegral_algebraMap
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := PowerSeries K) (by decide : 0 < 2) hi
  apply h1
  apply first_square y _ h0
  apply IsFractionRing.injective (PowerSeries K) T
  rw [map_pow,hy,he]

variable {n : ℕ} {u : V n} {e : Axes n} {c : Vars n → R n} {ι : R n →+* L}

theorem initial_square (inj : Function.Injective ι)
    (he : MvPowerSeries.constantCoeff (u (e none)) ≠ 0)
    (hc : ∀ j, u (e (some j)) = c (.inl j) * u (e none)) (hu : u ⬝ᵥ u = 1)
    (hm : ∀ j, ι (c j) ∈ E) {a : Fin n → PowerSeries K}
    (ha : ∀ i, f ⟨_,hm (.inl i)⟩ = algebraMap (PowerSeries K) T (a i))
    (h0 : constantCoeff (energy a) = 0) (h1 : coeff 1 (energy a) ≠ 0) :
    Unoriented f (scale ι u e) := by
  let d : Fin n → E := fun i => ⟨_,hm (.inl i)⟩
  let z : E := 1 + ∑ i, d i ^ 2
  have hz : (z : L) = scale ι u e ^ 2 := by
    rw [scale_square inj he hc hu]
    simp [z,d]
  have ht : f z = algebraMap (PowerSeries K) T (energy a) := by
    have hh (i) : f (d i) = algebraMap (PowerSeries K) T (a i) := ha i
    simp only [z,energy,map_add,map_one,map_sum,map_pow,hh]
  have hs : scale ι u e ^ 2 ∈ E := hz ▸ z.2
  refine ⟨hs,fun t => ?_⟩
  rw [show (⟨_,hs⟩ : E) = z from Subtype.ext hz.symm,ht]
  exact series_nonsquare h0 h1 t

end Ivrii.Formal.NullArc
