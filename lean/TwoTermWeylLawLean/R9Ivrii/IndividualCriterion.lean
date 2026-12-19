module
public import TwoTermWeylLawLean.R9Ivrii.SingleLineExchange

/-! ## Individual algebraicity is detected over the incoming line alone -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n : ℕ} {p u : V n} {e : Axes n} {c : Vars n → R n} {G : Graph n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem individual_criterion (hu : u ⬝ᵥ u = 1) (hg : G.Incident p)
    (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (he : constantCoeff (u (e none)) ≠ 0)
    (ha : ∀ i, u (e (some i)) = c (.inl i) * u (e none) ∧
      p (e (some i)) = c (.inr i) + c (.inl i) * p (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0) :
    let ι := algebraMap (R n) L
    Transcendental (lineField ℝ ι c).toSubfield (ι (p (e none))) ↔
      AlgebraicIndependent ℝ p := by
  intro ι
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have hi : AlgebraicIndependent ℝ (ι ∘ c) := (independent_of_jacobian hc).map'
    (f := IsScalarTower.toAlgHom ℝ (R n) L) inj
  have hx := single_line_exchange (p := p) (e := e) (c := c) ι (fun i => (ha i).2)
  rw [AlgebraicIndependent.sumElim_iff,and_iff_right hi,
    algebraicIndependent_unique_type_iff (ι := Unit)] at hx
  have heq : Transcendental (lineField ℝ ι c).toSubfield (ι (p (e none))) ↔
      Transcendental (Algebra.adjoin ℝ (range (ι ∘ c))) (ι (p (e none))) :=
    not_congr algebraic_adjoin_iff.symm
  rw [heq,hx]
  constructor
  · intro h
    apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℝ (R n) L)
    exact h.comp Sum.inr Sum.inr_injective
  · intro hp
    have hp' : AlgebraicIndependent ℝ (ι ∘ p) := hp.map'
      (f := IsScalarTower.toAlgHom ℝ (R n) L) inj
    obtain ⟨K,hK,hr,hpK,_⟩ := pencil_constants L (a := fun i => c (.inl i))
      ⟨e,c,he,ha,hc⟩ hu hg ht he (fun i => (ha i).1)
    let _ : Algebra ℝ K := ((algebraMap ℝ L).codRestrict K (fun r => by
      rw [← phase_constants n L]; exact hr r)).toAlgebra
    let _ : IsScalarTower ℝ K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    apply hp'.sumElim_of_tower (S := K) _ hK
    exact range_subset_iff.mpr fun j => ⟨⟨_,hpK j⟩,rfl⟩

end Ivrii.Formal
