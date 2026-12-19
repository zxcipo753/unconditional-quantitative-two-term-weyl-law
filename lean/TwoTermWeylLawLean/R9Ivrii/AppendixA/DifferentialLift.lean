module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.FreeDerivatives

/-! # Specialization of infinitely many derivatives through a finite core -/
@[expose] public section
noncomputable section
open Set Finsupp
namespace Ivrii.AppendixA.Diff
variable {σ ι F : Type} [LinearOrder σ] [LinearOrder ι] [Field F]

variable {v : Slot σ ι → F} {D : σ → Derivation ℤ F F} {a b : Slot σ ι}

open Ivrii.AppendixA.Transfer Filter
variable {k : ℕ} {S : Set F}

theorem Separants.core_finite [Finite σ] [Finite ι] (hs : Separants v k S) :
    Algebra.FiniteType ℤ (core v k S) := by
  have hf : (low v k ∪ (fun x => x⁻¹) '' S).Finite :=
    ((finite_low k).image v).union (hs.finite.image _)
  exact (Algebra.FiniteType.adjoin_of_finite (R := ℤ) hf).equiv
    (Subring.closureEquivAdjoinInt _).symm

theorem Separants.extend [Finite σ] [Finite ι] (hs : Separants v k S)
    {A : Type} [CommRing A] (f : core v k S →+* A) :
    ∃ g : Subring.closure (range v) →+* A, ∀ x (hx : x ∈ Subring.closure (range v))
      (hy : x ∈ core v k S), g ⟨x,hx⟩ = f ⟨x,hy⟩ := by
  let e := hs.independent.aevalEquiv
  let u := MvPolynomial.eval₂Hom f (fun _ : free v k => 0)
  let i := Subring.inclusion hs.generated
  refine ⟨(u.comp e.symm.toRingEquiv.toRingHom).comp i,?_⟩
  intro x hx hy
  let b : core v k S := ⟨x,hy⟩
  change u (e.symm (algebraMap (core v k S) (Algebra.adjoin (core v k S) (v '' free v k)) b)) = f b
  rw [e.symm.commutes]
  exact MvPolynomial.eval₂Hom_C _ _ _

theorem polynomial_lift {R J : Type} [CommRing R] [Algebra ℤ R] [Algebra.FiniteType ℤ R]
    (φ : MvPolynomial J R →+* ℝ*) : RealLift φ := by
  obtain ⟨f,hf⟩ := lift_finite_type (φ.comp MvPolynomial.C)
  choose u hu using fun j : J => Hyperreal.ofSeq_surjective (φ (MvPolynomial.X j))
  let g := fun n => MvPolynomial.eval₂Hom (f n) (fun j => u j n)
  let p : MvPolynomial J R →+* Seq := RingHom.pi g
  have he : val.comp p = φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hc : p (MvPolynomial.C r) = fun n => f n r := by
        funext n
        exact MvPolynomial.eval₂Hom_C _ _ _
      rw [RingHom.comp_apply,hc]
      exact hf r
    intro j
    have hx : p (MvPolynomial.X j) = u j := by
      funext n
      exact MvPolynomial.eval₂Hom_X' _ _ _
    rw [RingHom.comp_apply,hx]
    exact hu j
  exact ⟨g,fun x => DFunLike.congr_fun he x⟩

theorem Prolongs.real_lift [Finite σ] [Finite ι] [CharZero F]
    (h : Prolongs D v) (φ : F →+* ℝ*) :
    RealLift (φ.comp (Subring.closure (range v)).subtype) := by
  obtain ⟨k,_,S,hs⟩ := h.finite_separants 0
  have _ := hs.core_finite
  let e := hs.independent.aevalEquiv
  let B := Algebra.adjoin (core v k S) (v '' free v k)
  let p := (φ.comp B.val.toRingHom).comp e.toRingEquiv.toRingHom
  obtain ⟨f,hf⟩ := polynomial_lift p
  let g := e.symm.toRingEquiv.toRingHom.comp (Subring.inclusion hs.generated)
  refine ⟨fun n => (f n).comp g,fun x => (hf (g x)).trans ?_⟩
  change φ (e (e.symm (⟨x.val,hs.generated x.property⟩ : B))).val = φ x.val
  rw [e.apply_symm_apply]

end Ivrii.AppendixA.Diff
