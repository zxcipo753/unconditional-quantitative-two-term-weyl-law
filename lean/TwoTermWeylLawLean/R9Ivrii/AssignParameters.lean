module
public import TwoTermWeylLawLean.R9Ivrii.ArcChange

/-! ## Prescribing residues for a free collection of new parameters -/

public section
noncomputable section
open Set
namespace Ivrii.Formal.NullArc

variable {I K B L T U : Type} [Field K] [Field B] [Field L] [Field T] [Field U]
    {E : Subfield L} {f : E →+* T} {v : I → L}

theorem independent_smaller {D : Subfield L} (h : D ≤ E)
    (hi : AlgebraicIndependent E v) : AlgebraicIndependent D v :=
  (monomial_independence _ _).mpr (subfield_independent h
    ((monomial_independence _ _).mp hi))

theorem extend_parameters (hi : AlgebraicIndependent E v)
    {k : T →+* U} {z : I → U} (hz : AlgebraicIndependent k.fieldRange z) (f : E →+* T) :
    ∃ g : generated E (range v) →+* U, Extends (k.comp f) g ∧
      ∀ i, g ⟨v i,generated_mem E (mem_range_self i)⟩ = z i := by
  have hle : (k.comp f).fieldRange ≤ k.fieldRange := by
    intro x hx
    obtain ⟨r,rfl⟩ := RingHom.mem_fieldRange.mp hx
    exact RingHom.mem_fieldRange.mpr ⟨f r,rfl⟩
  let _ := (k.comp f).toAlgebra
  have hj := independent_along (k.comp f) (independent_smaller hle hz)
  obtain ⟨g,hg⟩ := rational_rename hi hj
  exact ⟨g.toRingHom,⟨le_generated _ _,fun x hx => g.commutes ⟨x,hx⟩⟩,hg⟩


theorem assign_parameters (hi : AlgebraicIndependent E v) (K : Type) [Field K] [Algebra ℝ K]
    [Algebra (PowerSeries K) T] [IsFractionRing (PowerSeries K) T] (f : E →+* T) :
    ∃ (B : Type) (_ : Field B) (_ : Algebra ℝ B) (_ : IsAlgClosed B)
      (j : K →ₐ[ℝ] B) (k : T →+* FractionRing (PowerSeries B)) (z : I → B),
      ArcChange j k ∧ AlgebraicIndependent j.toRingHom.fieldRange z ∧
      ∃ g : generated E (range v) →+* FractionRing (PowerSeries B), Extends (k.comp f) g ∧
        ∀ i, g ⟨v i,generated_mem E (mem_range_self i)⟩ =
          constantMap (FractionRing (PowerSeries B)) (z i) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  obtain ⟨B,hB,_,_,j,z,hz⟩ := ambient_extension K I
  let _ : Algebra ℝ B := (j.comp (algebraMap ℝ K)).toAlgebra
  let φ : K →ₐ[ℝ] B := { j with commutes' := fun _ => rfl }
  let U := FractionRing (PowerSeries B)
  obtain ⟨k,hk⟩ := ArcChange.exists (T := T) (U := U) φ
  exact ⟨B,hB,inferInstance,inferInstance,φ,k,z,hk,hz,
    extend_parameters hi (fresh_constants j k hk hz) f⟩

end Ivrii.Formal.NullArc
