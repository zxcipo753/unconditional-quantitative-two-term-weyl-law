module
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.SeriesModel

/-! # Real points for finite subrings of the hyperreal phase fraction field -/
@[expose] public section
noncomputable section
open Polynomial Filter Set
namespace Ivrii.AppendixA.Diff
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open MvPowerSeries Formal

theorem InModel.many {A : Type} [CommRing A] (h : InModel A) (n : ℕ) :
    InModel (MvPowerSeries (Fin n) A) := by
  induction n with
  | zero =>
    let e := isEmptyEquiv (Fin 0) A
    exact h.pull e.toRingEquiv.toRingHom e.injective
  | succ n ih =>
    let e := MvPowerSeries.finSuccEquiv A n
    exact ih.series.pull e.toRingEquiv.toRingHom e.injective

theorem hyper_model : InModel ℝ* := by
  have hr : RealBase ℝ := fun _ _ _ _ f => ⟨f⟩
  exact ⟨ℝ*,inferInstance,inferInstance,inferInstance,RingHom.id _,Function.injective_id,
    ultra_cross (hyperfilter ℕ) real_cross,ultra_base (hyperfilter ℕ) hr⟩

abbrev Ambient (n : ℕ) := Series (Vars n) ℝ*

def RealPoints (n : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra (Ambient n) L)
    (_ : IsFractionRing (Ambient n) L), FinitePoints L

theorem phase_model (n : ℕ) : InModel (Ambient n) := by
  let e := MvPowerSeries.renameEquiv ℝ* (Fintype.equivFin (Vars n))
  exact (hyper_model.many _).pull e.toRingEquiv.toRingHom e.injective

theorem phase_points (n : ℕ) : RealPoints n := by
  obtain ⟨F,_,_,_,f,hf,_,hp⟩ := phase_model n
  let _ : IsDomain (Ambient n) := NoZeroDivisors.to_isDomain _
  let L := FractionRing (Ambient n)
  let _ : CharZero L := charZero_of_injective_algebraMap
    ((algebraMap (Ambient n) L).comp (MvPowerSeries.C (σ := Vars n) (R := ℝ*))).injective
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,
    hp.points (IsFractionRing.lift (K := L) hf)⟩

end Ivrii.AppendixA.Diff
