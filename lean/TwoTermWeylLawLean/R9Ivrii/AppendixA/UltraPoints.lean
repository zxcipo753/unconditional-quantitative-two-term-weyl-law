module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.UltraRoot

/-! # Finite presentations descend through arbitrary ultrapowers -/
@[expose] public section
noncomputable section
open Polynomial Filter Set
namespace Ivrii.AppendixA.Diff
variable {K : Type} [Field K]

variable {ι : Type} (U : Ultrafilter ι)
local notation "G" => Germ (U : Filter ι) K

def RealBase (K : Type) [Field K] : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra ℤ S] [Algebra.FiniteType ℤ S],
    (S →+* K) → Nonempty (S →+* ℝ)

variable {S : Type} [CommRing S]
theorem ultra_presentation {σ : Type} (π : MvPolynomial σ ℤ →+* S)
    (hπ : Function.Surjective π) (hfg : (RingHom.ker π).FG) (φ : S →+* G) :
    Nonempty (S →+* K) := by
  classical
  choose f hf using fun i : σ => ultra_surj U (φ (π (MvPolynomial.X i)))
  let g := MvPolynomial.eval₂Hom (Int.castRingHom (ι → K)) f
  have he : (ultra K U).comp g = φ.comp π := by
    apply MvPolynomial.ringHom_ext
    · intro z
      exact DFunLike.congr_fun (Subsingleton.elim (((ultra K U).comp g).comp MvPolynomial.C)
        ((φ.comp π).comp MvPolynomial.C)) z
    · intro i
      change (ultra K U) (MvPolynomial.eval₂Hom _ f (MvPolynomial.X i)) = _
      rw [MvPolynomial.eval₂Hom_X']
      exact hf i
  let u (k) := (Pi.evalRingHom (fun _ : ι => K) k).comp g
  obtain ⟨T,hT⟩ := hfg
  have hgood : ∀ᶠ k in (U : Filter ι), RingHom.ker π ≤ RingHom.ker (u k) := by
    have hall : ∀ᶠ k in (U : Filter ι), ∀ p ∈ T, u k p = 0 := by
      apply (eventually_all_finset T).mpr
      intro p hp
      have hp' : p ∈ RingHom.ker π := by
        rw [← hT]
        exact Submodule.subset_span hp
      have hh : (ultra K U) (g p) = 0 := by
        rw [← RingHom.comp_apply,he,RingHom.comp_apply,RingHom.mem_ker.mp hp',map_zero]
      have ht : g p =ᶠ[(U : Filter ι)] (fun _ => 0) := Germ.coe_eq.mp hh
      exact ht
    filter_upwards [hall] with k hk
    rw [← hT]
    exact Submodule.span_le.mpr (fun p hp => RingHom.mem_ker.mpr (hk p hp))
  obtain ⟨k₀,h₀⟩ := hgood.exists
  obtain ⟨j,hj⟩ := hπ.hasRightInverse
  exact ⟨π.liftOfRightInverse j hj ⟨u k₀,h₀⟩⟩

theorem ultra_base (h : RealBase K) : RealBase G := by
  intro A _ _ _ φ
  let _ : Algebra.FinitePresentation ℤ A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨_,π,hπ,hfg⟩ := Algebra.FinitePresentation.out (R := ℤ) (A := A)
  obtain ⟨f⟩ := ultra_presentation U π.toRingHom hπ hfg φ
  exact h A f

theorem RealBase.points (h : RealBase K) {L : Type} [Field L] (ι : L →+* K) :
    FinitePoints L := by
  intro s hs
  let _ : Algebra.FiniteType ℤ (Subring.closure s) :=
    (Algebra.FiniteType.adjoin_of_finite (R := ℤ) hs).equiv
      (Subring.closureEquivAdjoinInt _).symm
  exact h _ (ι.comp (Subring.closure s).subtype)

end Ivrii.AppendixA.Diff
