module
public import TwoTermWeylLawLean.R9Ivrii.OneContactCoordinates

/-! ## A nonalgebraic second position after a nonzero chord is free -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {I L : Type} [Field L] [Algebra ℝ L] {a : I → L}

theorem independent_real_image (h : AlgebraicIndependent ℝ a) :
    AlgebraicIndependent (algebraMap ℝ L).fieldRange a := by
  let K := (algebraMap ℝ L).fieldRange
  let f : ℝ → K := fun x => ⟨_,RingHom.mem_fieldRange.mpr ⟨x,rfl⟩⟩
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨z,hz⟩ := RingHom.mem_fieldRange.mp y.2
    exact ⟨z,Subtype.ext hz⟩
  apply (monomial_independence K a).mpr
  exact ((monomial_independence ℝ a).mp h).map_of_surjective_injective
    f (AddMonoidHom.id L) hs (fun _ hx => hx) (fun x y => Algebra.smul_def x y)

variable {n : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n} {k : Axis n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem transcendental_second (h : Valid 2 P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (ht : P.travel 1 ≠ 0) (hp : AlgebraicIndependent ℝ (P.p 2)) (hk : P.u 1 k ≠ 0) :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c 1 P).toSubfield
    Transcendental F (ι (P.p 2 k)) := by
  intro ι F hy
  let K := (algebraMap ℝ L).fieldRange
  let A := (P.graph 0).markField ι K (P.p 1)
  let B := (P.graph 1).markField ι K (P.p 2)
  let E := (P.graph 1).markField ι F (P.p 2)
  let _ : FiniteDimensional F E :=
    (algebraic_step (q := 1) L h he ha hc hk hy).2
  have hi : AlgebraicIndependent K (ι ∘ P.p 2) :=
    independent_real_image (hp.map' (f := IsScalarTower.toAlgHom ℝ (R n) L)
      (IsFractionRing.injective (R n) L))
  have hdis : A.LinearDisjoint B := (consecutive_disjoint L h (i := 0) (by decide) ht).1
  have hind : AlgebraicIndependent A.toSubfield (ι ∘ P.p 2) :=
    disjoint_independent hdis.symm hi (fun j =>
      IntermediateField.subset_adjoin _ _ (Or.inl ⟨j,rfl⟩))
  obtain ⟨b,hb⟩ := one_contact_coordinates L (h.prefix (by decide)) he ha
  have hfin (i) : IsAlgebraic F ((ι ∘ P.p 2) i) :=
    algebraic_in_field (E := E) (IntermediateField.subset_adjoin _ _ (Or.inl ⟨i,rfl⟩))
  have heq : F = generated A.toSubfield (range b) := hb
  rw [heq] at hfin
  exact Nat.not_succ_le_self n (parameter_count hind hfin)

end Ivrii.Formal
