module
public import TwoTermWeylLawLean.R9Ivrii.SecantIndependence

/-! ## Independence after adjoining auxiliary parameters and algebraic coordinates -/

public section
noncomputable section
open Set MvPolynomial Submodule
namespace Ivrii.Formal

variable {L M I : Type} [Field L] [Field M] {F T : Subfield M}
    {u : I → M} {x : M}

theorem free_parameters (hle : F ≤ T) (hx : Transcendental F x) (hm : x ∈ T)
    (hu : AlgebraicIndependent T u) : Transcendental (generated F (range u)) x := by
  apply transcendental_from_powers
  refine independent_generated hle ((monomial_independence _ _).mp hu) ?_
    (independent_powers hx) (fun n => T.pow_mem hm n)
  rw [Algebra.adjoin_range_eq_range_aeval]
  let f := (aeval u : MvPolynomial I F →ₐ[F] M).toLinearMap
  have he : f ∘ (basisMonomials I F) = (fun d : I →₀ ℕ => d.prod fun i k => u i ^ k) := by
    funext d
    simp only [f,Function.comp_apply,coe_basisMonomials,AlgHom.toLinearMap_apply,
      aeval_monomial,map_one,one_mul]
  change LinearMap.range f ≤ _
  rw [LinearMap.range_eq_map,← (basisMonomials I F).span_eq,map_span,← range_comp,he]

namespace RayPlane.Ground

variable {R : RayPlane L} {E : Subfield L} {h : R.Ground E}
    {S : Set E} {j : E →+* M}

theorem Spans.preserves (hs : h.Spans S)
    (hc : ∀ r, j (h.incl r) ∈ F) (ha : j h.a ∈ F) (hb : j h.b ∈ F)
    (hle : F ≤ T) (hx : Transcendental F x) (hm : x ∈ T)
    (hu : AlgebraicIndependent T (fun i : S => j i.val)) :
    Transcendental (generated F (j.fieldRange : Set M)) x := by
  let P := generated F (range (fun i : S => j i.val))
  let Q := (algebraicClosure P M).toSubfield
  have hF : F ≤ Q := fun _ hz => mem_algebraicClosure_iff.mpr
    (algebraic_of_mem (le_generated _ _ hz))
  have hQ : generated F (j.fieldRange : Set M) ≤ Q := by
    apply generated_le hF
    intro z hz
    obtain ⟨v,rfl⟩ := RingHom.mem_fieldRange.mp hz
    apply mem_algebraicClosure_iff.mpr
    exact hs.algebraic (fun r => le_generated _ _ (hc r)) (le_generated _ _ ha)
      (le_generated _ _ hb) (fun s hs' => generated_mem _ (mem_range_self (f := fun i : S => j i.val) ⟨s,hs'⟩)) v
  exact fun hz => free_parameters hle hx hm hu
    (algebraic_below_closure (fun _ hv => mem_algebraicClosure_iff.mp (hQ hv)) hz)

end RayPlane.Ground
end Ivrii.Formal
