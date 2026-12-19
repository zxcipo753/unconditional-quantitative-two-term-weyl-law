module
public import TwoTermWeylLawLean.R9Ivrii.ArcIndependence
public import TwoTermWeylLawLean.R9Ivrii.DisjointTransfer

/-! ## Algebraic span of the parameters of a ray and change of generators -/

@[expose] public section
noncomputable section
open Set
namespace Ivrii.Formal.NullArc

variable {I J M : Type} [Field M] [Algebra ℝ M] {x : M} {v : I → M} {w : J → M}

def coords (v : I → M) : Subfield M :=
  (IntermediateField.adjoin ℝ (range v)).toSubfield

def hull (v : I → M) : Subfield M :=
  (algebraicClosure (coords v) M).toSubfield

theorem mem_hull : x ∈ hull v ↔ IsAlgebraic (coords v) x := mem_algebraicClosure_iff

theorem coords_hull (v : I → M) : coords v ≤ hull v :=
  fun _ hx => (algebraicClosure (coords v) M).algebraMap_mem ⟨_,hx⟩

theorem in_coords (v : I → M) (i : I) : v i ∈ coords v :=
  IntermediateField.subset_adjoin ℝ _ (mem_range_self i)

theorem in_hull (v : I → M) (i : I) : v i ∈ hull v :=
  coords_hull v (in_coords v i)

theorem real_coords (v : I → M) (r : ℝ) : algebraMap ℝ M r ∈ coords v :=
  (IntermediateField.adjoin ℝ (range v)).algebraMap_mem r

theorem real_hull (v : I → M) (r : ℝ) : algebraMap ℝ M r ∈ hull v :=
  coords_hull v (real_coords v r)

theorem coords_le {T : Subfield M} (hr : ∀ r, algebraMap ℝ M r ∈ T)
    (h : ∀ i, v i ∈ T) : coords v ≤ T := by
  let E : IntermediateField ℝ M := { T with algebraMap_mem' := hr }
  exact show IntermediateField.adjoin ℝ (range v) ≤ E from
    IntermediateField.adjoin_le_iff.mpr (range_subset_iff.mpr h)

theorem hull_closed (h : IsAlgebraic (hull v) x) : x ∈ hull v :=
  mem_hull.mpr (algebraic_below_closure (fun _ hy => mem_hull.mp hy) h)

theorem hull_le (h : ∀ i, v i ∈ hull w) : hull v ≤ hull w :=
  fun _ hx => hull_closed (algebraic_mono (coords_le (real_hull w) h) (mem_hull.mp hx))

theorem exchange [Fintype I] [Fintype J] (hi : AlgebraicIndependent ℝ v)
    (hc : Fintype.card I = Fintype.card J) (h : ∀ i, v i ∈ hull w) :
    AlgebraicIndependent ℝ w ∧ hull v = hull w := by
  obtain ⟨hw,he⟩ := field_exchange (b := w) hi hc (fun i => mem_hull.mp (h i))
  exact ⟨hw,Subfield.ext fun x => (mem_hull.trans (he x)).trans mem_hull.symm⟩

theorem independent_over {T : Subfield M} (hi : AlgebraicIndependent ℝ (Sum.elim w v))
    (ht : coords v ≤ T) (ha : T ≤ hull v) : AlgebraicIndependent T w := by
  let A := Algebra.adjoin ℝ (range v)
  have hle : ∀ z : A, (z : M) ∈ T := fun z =>
    ht (IntermediateField.algebra_adjoin_le_adjoin ℝ (range v) z.2)
  let φ : A →+* T := (algebraMap A M).codRestrict T hle
  let _ : Algebra A T := φ.toAlgebra
  let _ : IsScalarTower A T M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ : Algebra.IsAlgebraic A T := by
    constructor
    intro z
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom A T M)
      (IsScalarTower.toAlgHom A T M).injective).mp
      (algebraic_adjoin_iff.mpr (mem_hull.mp (ha z.2)))
  exact (AlgebraicIndependent.sumElim_iff.mp hi).2.extendScalars T

end Ivrii.Formal.NullArc
