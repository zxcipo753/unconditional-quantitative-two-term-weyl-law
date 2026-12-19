module
public import TwoTermWeylLawLean.R9Ivrii.RationalIntersection

/-! ## Intersection of the two coordinate fields by two descents of constants -/

public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {L I : Type} [Field L] {M F : Subfield L} {A B : I → Derivation ℤ L L}
    {a b : I → L} {z : L}

theorem CommuteFamily.swap (hc : CommuteFamily A B) : CommuteFamily B A :=
  fun i j x => (hc j i x).symm

theorem CommuteFamily.stable (hc : CommuteFamily A B) :
    DiffClosed A (stationary B) := by
  intro i x hx j
  rw [← hc,hx j,map_zero]

theorem CommuteFamily.coordinates (hc : CommuteFamily A B) (hb : ∀ i j, A i (b j) = 0) :
    DiffClosed A (coordinateField B b) := by
  apply diffClosed_adjoin
  · intro i x
    exact stationary_le_coord B b (hc.stable i x x.2)
  · rintro i _ ⟨j,rfl⟩
    rw [hb]
    exact (coordinateField B b).zero_mem

theorem coordinate_descent (hm : DiffClosed A M) (ha : ∀ i, a i ∈ F)
    (hm' : ∀ i, a i ∈ M) (hc : ∀ z ∈ M, z ∈ stationary A → z ∈ F)
    (hz : z ∈ M) (he : z ∈ coordinateField A a) : z ∈ F := by
  let K := F ⊓ M
  let H := IntermediateField.adjoin K (stationary A : Set L)
  have hl : coordinateField A a ≤ H.toSubfield := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨x,rfl⟩
      exact IntermediateField.subset_adjoin _ _ x.2
    · rintro _ ⟨i,rfl⟩
      exact H.algebraMap_mem ⟨_,ha i,hm' i⟩
  have h : z ∈ K := constants_descent inf_le_right hm
    (fun x hx h0 => ⟨hc _ hx h0,hx⟩) hz (hl he)
  exact h.1

theorem coordinate_intersection (hc : CommuteFamily A B) (ha : ∀ i, a i ∈ F)
    (hb : ∀ i, b i ∈ F) (hab : ∀ i j, A i (b j) = 0) (hba : ∀ i j, B i (a j) = 0)
    (hk : ∀ x ∈ stationary A, x ∈ stationary B → x ∈ F) :
    coordinateField A a ⊓ coordinateField B b ≤ F := by
  intro x hx
  have h1 (i) : a i ∈ coordinateField B b :=
    stationary_le_coord B b (fun j => hba j i)
  apply coordinate_descent (hc.coordinates hab) ha h1 _ hx.2 hx.1
  intro z hz he
  exact coordinate_descent hc.swap.stable hb (fun i j => hab j i) hk he hz

end Ivrii.Formal
