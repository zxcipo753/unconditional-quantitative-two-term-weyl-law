module
public import TwoTermWeylLawLean.R9Ivrii.RelativePencil

/-! ## The line and position subfields for X = b + y a -/

@[expose] public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {I L : Type} [Field L] {F H : Subfield L} {S : Set L} {x y : L}
    {a b : I → L}

def generated (F : Subfield L) (S : Set L) : Subfield L :=
  (IntermediateField.adjoin F S).toSubfield

theorem generated_le (h : F ≤ H) (hs : S ⊆ H) : generated F S ≤ H := by
  apply IntermediateField.adjoin_le_subfield _ _ _ hs
  rintro _ ⟨r,rfl⟩
  exact h r.2

theorem le_generated (F : Subfield L) (S : Set L) : F ≤ generated F S :=
  fun _ hx => (IntermediateField.adjoin F S).algebraMap_mem ⟨_,hx⟩

theorem generated_mem (F : Subfield L) (hx : x ∈ S) : x ∈ generated F S :=
  IntermediateField.subset_adjoin _ _ hx

def rayField (F : Subfield L) (a b : I → L) : Subfield L :=
  generated F (range a ∪ range b)

def pointField (F : Subfield L) (a b : I → L) (y : L) : Subfield L :=
  generated F (insert y (range fun j => b j + y * a j))

theorem rayField_a (F : Subfield L) (a b : I → L) (j : I) : a j ∈ rayField F a b :=
  generated_mem F (Or.inl (mem_range_self j))

theorem rayField_b (F : Subfield L) (a b : I → L) (j : I) : b j ∈ rayField F a b :=
  generated_mem F (Or.inr (mem_range_self j))

theorem pointField_y (F : Subfield L) (a b : I → L) (y : L) : y ∈ pointField F a b y :=
  generated_mem F (mem_insert _ _)

theorem pointField_x (F : Subfield L) (a b : I → L) (y : L) (i : I) :
    b i + y * a i ∈ pointField F a b y :=
  generated_mem F (mem_insert_of_mem _ (mem_range_self i))

theorem pointField_le (h : F ≤ H) (ha : ∀ i, a i ∈ H) (hb : ∀ i, b i ∈ H) :
    pointField F a b y ≤ insertRoot H y := by
  let E := insertRoot H y
  have hle := le_insertRoot H y
  apply generated_le (h.trans hle)
  rintro _ (rfl|⟨j,rfl⟩)
  · exact root_mem _ _
  · exact E.add_mem (hle (hb j)) (E.mul_mem (root_mem _ _) (hle (ha j)))

theorem incidence_coordinates (F : Subfield L) (a b : I → L) (y : L) :
    insertRoot (rayField F a b) y = generated (pointField F a b y) (range a) := by
  let K := pointField F a b y
  let E := generated K (range a)
  have hle : K ≤ E := le_generated _ _
  have ha (i) : a i ∈ E := generated_mem _ (mem_range_self i)
  have hy : y ∈ E := hle (pointField_y _ _ _ _)
  apply le_antisymm
  · apply insertRoot_le _ hy
    apply generated_le ((le_generated _ _).trans hle)
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ha i
    · have hh := E.sub_mem (hle (pointField_x F a b y i)) (E.mul_mem hy (ha i))
      rwa [add_sub_cancel_right] at hh
  · apply generated_le (pointField_le (le_generated _ _) (rayField_a F a b) (rayField_b F a b))
    rintro _ ⟨i,rfl⟩
    exact le_insertRoot _ _ (rayField_a _ _ _ _)

end Ivrii.Formal
