module
public import TwoTermWeylLawLean.R9Ivrii.HeightSpecialization

/-! ## No new algebraic elements from a pencil of constants (§1.4) -/

public section
noncomputable section
namespace Ivrii.Formal

variable {n : ℕ} {L : Type} [Field L] [CharZero L] {F M : Subfield L} {x y z : L}
    {D : Vars n → Derivation ℤ L L} {c : Vars n → L}

theorem pencil_integral (hd : CommuteFamily D D) (hm : DiffClosed D M)
    (hc : ∀ i j, D i (c j) = (Pi.single i 1 : Vars n → L) j)
    (hf : ∀ i, c i ∈ F) (hk : stationary D ≤ F)
    (ht : Transcendental M y) (hy : ∀ i, pencilOp D y i y = 0)
    (hz : z ∈ insertRoot M y) (hr : ∀ i, pencilOp D y i z = 0) :
    z ∈ insertRoot F y := by
  let A (i : Fin n) := D (.inl i)
  let B (i : Fin n) := D (.inr i)
  let a (i : Fin n) := c (.inl i)
  let b (i : Fin n) := c (.inr i)
  apply first_integral_descent (A := A) (B := B) (a := a) (b := b) ht
    (fun i => hm (.inl i)) (fun i => hm (.inr i))
    (fun i j => hd (.inl i) (.inl j)) (fun i j => hd (.inl i) (.inr j))
    (fun i j => hd (.inr i) (.inr j)) _ _ _ _
    (fun i => hf (.inl i)) (fun i => hf (.inr i)) _ hy hz hr
  · simp [A,a,hc,Pi.single_apply]
  · simp [B,b,hc,Pi.single_apply]
  · simp [A,b,hc]
  · simp [B,a,hc]
  · intro w h1 h2
    apply hk
    rintro (i|i)
    · exact h1 i
    · exact h2 i

theorem pencil_algebraic (hd : CommuteFamily D D) (hm : DiffClosed D F)
    (hc : ∀ i j, D i (c j) = (Pi.single i 1 : Vars n → L) j)
    (hf : ∀ i, c i ∈ F) (hk : stationary D ≤ F)
    (ht : Transcendental F y) (hy : ∀ i, pencilOp D y i y = 0)
    (ha : IsAlgebraic F x)
    (he : x ∈ IntermediateField.adjoin (insertRoot F y) (stationary (pencilOp D y) : Set L)) :
    x ∈ F := by
  have hm' : DiffClosed D (insertRoot F x) := hm.algebraic ha
  have ht' := transcendental_adjoin ht ha
  apply height_descent (le_insertRoot F x) ht' (pencilOp_stable hm' hy) _ (root_mem F x) he
  exact fun _ => pencil_integral hd hm' hc hf hk ht' hy

omit [CharZero L] in
theorem mark_generated {G : Graph n} {p : V n} {ι : R n →+* L}
    {δ : Fin n → Derivation ℤ L L}
    (hp : ∀ j i, δ i (ι (p j)) = 0) (hj : ∀ is i, δ i (ι (G.jet p is)) = 0)
    (F : Subfield L) (y : L) :
    (G.markField ι F p).toSubfield ≤
      (IntermediateField.adjoin (insertRoot F y) (stationary δ : Set L)).toSubfield := by
  let H := insertRoot F y
  let E := IntermediateField.adjoin H (stationary δ : Set L)
  apply IntermediateField.adjoin_le_subfield
  · rintro _ ⟨r,rfl⟩
    exact E.algebraMap_mem ⟨_,le_insertRoot F y r.2⟩
  rintro _ (⟨j,rfl⟩|⟨is,rfl⟩)
  · exact IntermediateField.subset_adjoin H _ (hp j)
  · exact IntermediateField.subset_adjoin H _ (hj is)

end Ivrii.Formal
