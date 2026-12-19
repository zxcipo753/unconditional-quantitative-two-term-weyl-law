module
public import TwoTermWeylLawLean.R9Ivrii.CoordinateSpecialization

/-! ## Descent using only the common constants inside the coefficient field -/

public section
noncomputable section
namespace Ivrii.Formal

variable {L I : Type} [Field L] {M F : Subfield L} {A B : I → Derivation ℤ L L}
    {a b : I → L} {y z : L}

theorem DiffClosed.inf (hm : DiffClosed A M) (hf : DiffClosed A F) :
    DiffClosed A (M ⊓ F) := fun i x h => ⟨hm i x h.1,hf i x h.2⟩

theorem relative_intersection (hc : CommuteFamily A B) (ha : ∀ i, a i ∈ F)
    (hb : ∀ i, b i ∈ F) (hab : ∀ i j, A i (b j) = 0) (hba : ∀ i j, B i (a j) = 0)
    (h1 : DiffClosed A M) (h2 : DiffClosed B M) (hma : ∀ i, a i ∈ M) (hmb : ∀ i, b i ∈ M)
    (hk : ∀ x ∈ M, x ∈ stationary A → x ∈ stationary B → x ∈ F) :
    (M ⊓ coordinateField A a) ⊓ (M ⊓ coordinateField B b) ≤ F := by
  intro x hx
  have ha' (i) : a i ∈ M ⊓ coordinateField B b :=
    ⟨hma i,stationary_le_coord B b (fun j => hba j i)⟩
  apply coordinate_descent (h1.inf (hc.coordinates hab)) ha ha' _ hx.2 hx.1.2
  intro z hz he
  have hb' (i) : b i ∈ M ⊓ stationary A := ⟨hmb i,fun j => hab j i⟩
  exact coordinate_descent (h2.inf hc.swap.stable) hb hb'
    (fun _ h => hk _ h.1 h.2) ⟨hz.1,he⟩ hz.2

variable [CharZero L] [Fintype I] [DecidableEq I]

theorem relative_integral_descent (ht : Transcendental M y)
    (ha : DiffClosed A M) (hb : DiffClosed B M)
    (haa : CommuteFamily A A) (hab : CommuteFamily A B) (hbb : CommuteFamily B B)
    (h1 : ∀ i j, A i (a j) = (Pi.single i 1 : I → L) j)
    (h2 : ∀ i j, B i (b j) = (Pi.single i 1 : I → L) j)
    (h3 : ∀ i j, A i (b j) = 0) (h4 : ∀ i j, B i (a j) = 0)
    (ha' : ∀ i, a i ∈ F) (hb' : ∀ i, b i ∈ F)
    (hma : ∀ i, a i ∈ M) (hmb : ∀ i, b i ∈ M)
    (hk : ∀ x ∈ M, x ∈ stationary A → x ∈ stationary B → x ∈ F)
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
  have he := relative_intersection hab ha' hb' h3 h4 ha hb hma hmb hk
  exact insertRoot_le (he.trans (le_insertRoot F y)) (root_mem F y) hh

end Ivrii.Formal
