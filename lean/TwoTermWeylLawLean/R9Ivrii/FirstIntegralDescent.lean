module
public import TwoTermWeylLawLean.R9Ivrii.CoordinateIntersection

/-! ## Rational first integrals descend to every field containing the
coordinates and the joint constants

Apply the coefficient bound to both y and its inverse, then intersect. -/

public section
noncomputable section
namespace Ivrii.Formal

variable {I L : Type} [Field L] [CharZero L] [Fintype I] [DecidableEq I]
    {A B : I → Derivation ℤ L L} {F M : Subfield L} {a b : I → L} {y z : L}

theorem first_integral_descent (ht : Transcendental M y)
    (ha : DiffClosed A M) (hb : DiffClosed B M)
    (haa : CommuteFamily A A) (hab : CommuteFamily A B) (hbb : CommuteFamily B B)
    (h1 : ∀ i j, A i (a j) = (Pi.single i 1 : I → L) j)
    (h2 : ∀ i j, B i (b j) = (Pi.single i 1 : I → L) j)
    (h3 : ∀ i j, A i (b j) = 0) (h4 : ∀ i j, B i (a j) = 0)
    (ha' : ∀ i, a i ∈ F) (hb' : ∀ i, b i ∈ F)
    (hk : ∀ x ∈ stationary A, x ∈ stationary B → x ∈ F)
    (hy : ∀ i, lineOp A B y i y = 0) (hm : z ∈ insertRoot M y)
    (hr : ∀ i, lineOp A B y i z = 0) : z ∈ insertRoot F y := by
  have h0 := pencil_descent ht ha hb hab haa h1 hy hm hr
  have hti : Transcendental M y⁻¹ := by
    intro h
    exact ht (by simpa using IsAlgebraic.inv h)
  have hyi (i) : lineOp B A y⁻¹ i y⁻¹ = 0 := by
    rw [Derivation.leibniz_inv,inverted_line ht.ne_zero hy,smul_zero]
  have hi := pencil_descent hti hb ha hab.swap hbb h2 hyi
    ((inverse_root M y).symm ▸ hm : z ∈ insertRoot M y⁻¹) (inverted_line ht.ne_zero hr)
  rw [inverse_root] at hi
  have hh := rational_intersection ht inf_le_left inf_le_left h0 hi
  have he := coordinate_intersection hab ha' hb' h3 h4 hk
  refine insertRoot_le ?_ (root_mem F y) hh
  exact fun _ h => le_insertRoot F y (he ⟨h.1.2,h.2.2⟩)

end Ivrii.Formal
