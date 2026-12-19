module
public import TwoTermWeylLawLean.R9Ivrii.IncidenceCoordinates
import Mathlib.Tactic.Ring

/-! ## Exact rational first-integral field of the pencil (§1.4) -/

public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {I L : Type} [Field L] [DecidableEq I] {M F : Subfield L}
    {A B : I → Derivation ℤ L L} {a b : I → L} {y : L}

theorem line_coordinate (h1 : ∀ i j, A i (a j) = (Pi.single i 1 : I → L) j)
    (h4 : ∀ i j, B i (a j) = 0) (i j : I) :
    lineOp A B y i (a j) = (Pi.single i 1 : I → L) j := by
  rw [lineOp_apply,h1,h4,mul_zero,sub_zero]

theorem point_stationary (hk : F ≤ stationary A ⊓ stationary B)
    (h1 : ∀ i j, A i (a j) = (Pi.single i 1 : I → L) j)
    (h2 : ∀ i j, B i (b j) = (Pi.single i 1 : I → L) j)
    (h3 : ∀ i j, A i (b j) = 0) (h4 : ∀ i j, B i (a j) = 0)
    (hy : ∀ i, lineOp A B y i y = 0) :
    pointField F a b y ≤ stationary (lineOp A B y) := by
  apply generated_le
  · intro x hx i
    rw [lineOp_apply,(hk hx).1 i,(hk hx).2 i,mul_zero,sub_zero]
  rintro _ (rfl|⟨j,rfl⟩)
  · exact hy
  · intro i
    rw [map_add,Derivation.leibniz,hy,smul_zero,add_zero,smul_eq_mul,
      line_coordinate h1 h4,lineOp_apply,h2,h3]
    ring

theorem rational_integrals [CharZero L] [Fintype I] (ht : Transcendental M y)
    (ha : DiffClosed A M) (hb : DiffClosed B M)
    (haa : CommuteFamily A A) (hab : CommuteFamily A B) (hbb : CommuteFamily B B)
    (h1 : ∀ i j, A i (a j) = (Pi.single i 1 : I → L) j)
    (h2 : ∀ i j, B i (b j) = (Pi.single i 1 : I → L) j)
    (h3 : ∀ i j, A i (b j) = 0) (h4 : ∀ i j, B i (a j) = 0)
    (hma : ∀ i, a i ∈ M) (hmb : ∀ i, b i ∈ M)
    (hy : ∀ i, lineOp A B y i y = 0) :
    insertRoot M y ⊓ stationary (lineOp A B y) =
      pointField (M ⊓ (stationary A ⊓ stationary B)) a b y := by
  let K := M ⊓ (stationary A ⊓ stationary B)
  have hk : K ≤ stationary A ⊓ stationary B := inf_le_right
  have hp := point_stationary hk h1 h2 h3 h4 hy
  refine le_antisymm ?_ (le_inf (pointField_le inf_le_left hma hmb) hp)
  intro z hz
  have hd := relative_integral_descent ht ha hb haa hab hbb h1 h2 h3 h4
    (rayField_a K a b) (rayField_b K a b) hma hmb
    (fun _ hx hx' hx'' => le_generated _ _ ⟨hx,hx',hx''⟩) hy hz.1 hz.2
  rw [incidence_coordinates] at hd
  exact stationary_coordinates hp (line_coordinate h1 h4) hz.2 hd

end Ivrii.Formal
