module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.SequenceSeries
public import Mathlib
public import Mathlib.RingTheory.FinitePresentation

/-! # Real points of hyperreal coefficient rings with finitely many defining relations

The generators may be infinite in number. The finite constraint is imposed on
the ideal of relations. Every real evaluation below respects the entire ideal. -/
@[expose] public section
noncomputable section
open Filter
namespace Ivrii.AppendixA.Transfer
variable {S : Type} [CommRing S]

def RealLift (φ : S →+* ℝ*) : Prop :=
  ∃ ψ : ℕ → S →+* ℝ, ∀ x, val (fun k => ψ k x) = φ x

theorem lift_presentation {σ : Type} (π : MvPolynomial σ ℤ →+* S)
    (hπ : Function.Surjective π) (hfg : (RingHom.ker π).FG) (φ : S →+* ℝ*) :
    RealLift φ := by
  classical
  choose f hf using fun i : σ => Hyperreal.ofSeq_surjective (φ (π (MvPolynomial.X i)))
  let g := MvPolynomial.eval₂Hom (Int.castRingHom Seq) f
  have he : val.comp g = φ.comp π := by
    apply MvPolynomial.ringHom_ext
    · intro z
      exact DFunLike.congr_fun (Subsingleton.elim ((val.comp g).comp MvPolynomial.C)
        ((φ.comp π).comp MvPolynomial.C)) z
    · intro i
      change val (MvPolynomial.eval₂Hom _ f (MvPolynomial.X i)) = _
      rw [MvPolynomial.eval₂Hom_X']
      exact hf i
  let u (k) := (ev k).comp g
  obtain ⟨T,hT⟩ := hfg
  have hgood : ∀ᶠ k in hyperfilter ℕ, RingHom.ker π ≤ RingHom.ker (u k) := by
    have hall : ∀ᶠ k in hyperfilter ℕ, ∀ p ∈ T, u k p = 0 := by
      apply (eventually_all_finset T).mpr
      intro p hp
      have hp' : p ∈ RingHom.ker π := by
        rw [← hT]
        exact Submodule.subset_span hp
      have hh : val (g p) = 0 := by
        rw [← RingHom.comp_apply,he,RingHom.comp_apply,RingHom.mem_ker.mp hp',map_zero]
      have ht : g p =ᶠ[hyperfilter ℕ] (fun _ => 0) := Germ.coe_eq.mp hh
      exact ht
    filter_upwards [hall] with k hk
    rw [← hT]
    exact Submodule.span_le.mpr (fun p hp => RingHom.mem_ker.mpr (hk p hp))
  obtain ⟨k₀,h₀⟩ := hgood.exists
  obtain ⟨j,hj⟩ := hπ.hasRightInverse
  let lift (k) (h : RingHom.ker π ≤ RingHom.ker (u k)) :=
    π.liftOfRightInverse j hj ⟨u k,h⟩
  let ψ := fun k => if h : RingHom.ker π ≤ RingHom.ker (u k) then lift k h else lift k₀ h₀
  refine ⟨ψ,?_⟩
  intro x
  obtain ⟨p,rfl⟩ := hπ x
  have hv : val (g p) = φ (π p) := DFunLike.congr_fun he p
  rw [← hv]
  apply Germ.coe_eq.mpr
  filter_upwards [hgood] with k hk
  change ψ k (π p) = u k p
  rw [show ψ k = lift k hk from dite_eq_left hk]
  exact π.liftOfRightInverse_comp_apply j hj ⟨u k,hk⟩ p

theorem lift_finite_type [Algebra ℤ S] [Algebra.FiniteType ℤ S] (φ : S →+* ℝ*) : RealLift φ := by
  let _ : Algebra.FinitePresentation ℤ S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨_,π,hπ,hfg⟩ := Algebra.FinitePresentation.out (R := ℤ) (A := S)
  exact lift_presentation π.toRingHom hπ hfg φ

end Ivrii.AppendixA.Transfer
