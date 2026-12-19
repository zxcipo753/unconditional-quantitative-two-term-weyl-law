module
public import TwoTermWeylLawLean.R9Ivrii.PhaseReality
public import TwoTermWeylLawLean.R9Ivrii.PencilDescent

/-! ## Descent from the imaginary extension to arbitrary real subfields -/

public section
noncomputable section
namespace Ivrii.Formal

variable {L M : Type} [Field L] [Field M] {E F : Subfield L} {z : M} {x : L}

theorem imaginaryBase_mono (j : L →+* M) (hle : E ≤ F) (z : M) :
    imaginaryBase E j z ≤ imaginaryBase F j z := by
  apply insertRoot_le _ (root_mem _ _)
  rintro _ ⟨x,hx,rfl⟩
  exact le_insertRoot _ _ (Subfield.mem_map.mpr ⟨_,hle hx,rfl⟩)

theorem imaginaryBase_mem (j : L →+* M) (z : M) (hx : x ∈ E) :
    j x ∈ imaginaryBase E j z :=
  le_insertRoot _ _ (Subfield.mem_map.mpr ⟨_,hx,rfl⟩)

theorem imaginary_descent (j : L →+* M) (hz : z ^ 2 = -1)
    (hr : ∀ t : L, t ^ 2 ≠ -1) (hm : j x ∈ imaginaryBase E j z) : x ∈ E := by
  have hs : z ^ 2 ∈ E.map j := by rw [hz]; exact (E.map j).neg_mem (E.map j).one_mem
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,_,rfl⟩,he⟩ := quadratic_form hs hm
  by_cases hb : b = 0
  · rw [hb,map_zero,zero_mul,add_zero] at he
    exact (j.injective he).symm ▸ ha
  have hn : j b ≠ 0 := fun h => hb (j.injective (h.trans (map_zero _).symm))
  apply (imaginary_outside j hz hr ((x-a)/b)).elim
  rw [map_div₀,map_sub,he,add_sub_cancel_left,mul_comm (j b),mul_div_cancel_right₀ _ hn]

end Ivrii.Formal
