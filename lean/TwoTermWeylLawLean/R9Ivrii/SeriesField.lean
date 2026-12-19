module
public import TwoTermWeylLawLean.R9Ivrii.FreeCenter

/-! ## A subfield represented in the series ring contains its relative algebraic closure there

In characteristic zero each minimal polynomial stays separable on reduction,
since the coefficient field embeds into the residue field. The chosen root
is then recovered by simple-root lifting. -/

@[expose] public section
noncomputable section
open Polynomial
namespace Ivrii.Formal.NullArc

theorem factor_range {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) {g : T →+* S} (hi : Function.Injective g)
    (h : ∀ x, ∃ y, g y = f x) : ∃ j : R →+* T, ∀ x, g (j x) = f x := by
  choose j hj using h
  let u : R →+* T := {
    toFun := j
    map_zero' := hi (by rw [hj,map_zero,map_zero])
    map_one' := hi (by rw [hj,map_one,map_one])
    map_add' := fun x y => hi (by rw [hj,map_add,map_add,hj,hj])
    map_mul' := fun x y => hi (by rw [hj,map_mul,map_mul,hj,hj]) }
  exact ⟨u,hj⟩

variable {K M : Type} [Field K] [Field M] [Algebra (PowerSeries K) M] {F : Subfield M}

def InSeries (K : Type) [Field K] [Algebra (PowerSeries K) M] (F : Subfield M) : Prop :=
  ∀ x ∈ F, ∃ s : PowerSeries K, algebraMap (PowerSeries K) M s = x

theorem InSeries.hom (h : InSeries K F) (o : Origin K M) :
    ∃ j : F →+* PowerSeries K, ∀ x, algebraMap (PowerSeries K) M (j x) = (x : M) :=
  factor_range F.subtype o.inj fun x => h x x.2

theorem InSeries.specialize (h : InSeries K F) (o : Origin K M) :
    ∃ j : F →+* K, ∀ x : F, o.Res (x : M) (j x) := by
  obtain ⟨u,hu⟩ := h.hom o
  refine ⟨PowerSeries.constantCoeff.comp u, fun x => ?_⟩
  exact (hu x) ▸ o.series (u x)

theorem InSeries.algebraic [CharZero M] (h : InSeries K F) (o : Origin K M)
    {x : M} (hx : IsAlgebraic F x) :
    ∃ s : PowerSeries K, algebraMap (PowerSeries K) M s = x := by
  obtain ⟨u,hu⟩ := h.hom o
  let p := (minpoly F x).map u
  have hm : p.Monic := (minpoly.monic hx.isIntegral).map u
  have hz : aeval x p = 0 := by
    have he : (algebraMap (PowerSeries K) M).comp u = algebraMap F M := RingHom.ext hu
    rw [aeval_def]
    unfold p
    rw [eval₂_map,he,← aeval_def,minpoly.aeval]
  obtain ⟨a,ha⟩ := o.integral (Origin.integral_root (p := p) (by rw [hm.leadingCoeff]; exact isUnit_one) hz)
  have hs : p.Separable := (minpoly.irreducible hx.isIntegral).separable.map
  have hr : eval₂ PowerSeries.constantCoeff a p = 0 := by
    have ht := ha.eval p
    rw [hz] at ht
    exact ht.unique o.zero
  obtain ⟨s,he,_⟩ := ha.monic_lift hm hz (hs.eval₂_derivative_ne_zero _ hr)
  exact ⟨s,he⟩

end Ivrii.Formal.NullArc
