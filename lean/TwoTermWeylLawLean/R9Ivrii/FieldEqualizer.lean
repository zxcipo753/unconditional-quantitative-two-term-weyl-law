module
public import TwoTermWeylLawLean.R9Ivrii.AlignedFields
public import TwoTermWeylLawLean.R9Ivrii.DistinctEmbedding

/-! ## Descent by comparing all embeddings over a subfield

The equalizer test accommodates both algebraic and transcendental
elements, with no finite-generation assumption on the ambient field. -/

public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {I L : Type} [Field L] [CharZero L] {F : Subfield L} {x : L}

theorem rational_equalizer [IsAlgClosed L]
    (h : ∀ {M : Type} [Field M] [CharZero M] (f g : L →+* M),
      (∀ a ∈ F, f a = g a) → f x = g x) : x ∈ F := by
  by_contra hx
  by_cases ha : IsAlgebraic F x
  · let T := IntermediateField.adjoin F ({x} : Set L)
    let _ : Algebra.IsAlgebraic F T := IntermediateField.isAlgebraic_adjoin_simple ha.isIntegral
    let y : T := ⟨x,root_mem _ _⟩
    obtain ⟨σ,hσ⟩ := distinct_embedding y hx
    let τ : AlgebraicClosure L →ₐ[L] L := IsAlgClosed.lift
    let j := τ.toRingHom.comp σ.toRingHom
    obtain ⟨M,_,_,f,g,hg⟩ := ambient_pair (F := T.toSubfield) j
    have he (a : F) : j (algebraMap F T a) = (a : L) := by
      change τ (σ (algebraMap F T a)) = _
      rw [σ.commutes,IsScalarTower.algebraMap_apply F L (AlgebraicClosure L),τ.commutes]
      rfl
    have hf : ∀ a ∈ F, f a = g a :=
      fun a ha => (hg ⟨_,le_insertRoot _ _ ha⟩).trans (congrArg g (he ⟨a,ha⟩))
    have h0 : j y = x := g.injective ((hg y).symm.trans (h f g hf))
    exact hσ (τ.injective (h0.trans (τ.commutes x).symm))
  · have ht : Transcendental F x := ha
    have hn : Transcendental F (-x) := by
      intro h0
      exact ht (by simpa only [neg_neg] using h0.neg)
    have h1 : AlgebraicIndependent F (fun _ : Unit => x) :=
      algebraicIndependent_unique_type_iff.mpr ht
    have h2 : AlgebraicIndependent F (fun _ : Unit => -x) :=
      algebraicIndependent_unique_type_iff.mpr hn
    obtain ⟨M,_,_,f,g,hfg,he⟩ := align h1 h2
    have hm : x = -x := g.injective ((h f g hfg).symm.trans (he ()))
    have h0 : (2 : L)*x = 0 := by rw [two_mul,← sub_neg_eq_add,← hm,sub_self]
    exact ht.ne_zero ((mul_eq_zero.mp h0).resolve_left (two_ne_zero' L))

theorem equalizer {K : Subfield L} {y : L}
    (h : ∀ {M : Type} [Field M] [CharZero M] (f g : L →+* M),
      (∀ a ∈ K, f a = g a) → f y = g y) : y ∈ K := by
  let N := AlgebraicClosure L
  let j := algebraMap L N
  have h1 : j y ∈ K.map j := by
    apply rational_equalizer
    intro M _ _ f g he
    exact h (f.comp j) (g.comp j) (fun a ha => he _ (Subfield.mem_map.mpr ⟨_,ha,rfl⟩))
  obtain ⟨z,hz,hz'⟩ := Subfield.mem_map.mp h1
  exact (j.injective hz') ▸ hz

end Ivrii.Formal
