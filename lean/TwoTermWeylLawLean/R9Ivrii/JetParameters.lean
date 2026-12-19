module
public import TwoTermWeylLawLean.R9Ivrii.StationaryBasis

/-! ## The rational constants at a free contact are position functions -/

public section
noncomputable section
open Set
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {L : Type} [Field L] [CharZero L] [Algebra ℝ L]
    {F : Subfield L} {y : L} {b : Vars n → L} {p : Axis n → L}
    {D : Vars n → Derivation ℤ L L} {e : Axes n}

theorem pencil_position (hd : CommuteFamily D D) (hm : DiffClosed D F)
    (hc : ∀ i j, D i (b j) = (Pi.single i 1 : Vars n → L) j)
    (hf : ∀ i, b i ∈ F) (hk : stationary D ≤ coords p)
    (ht : Transcendental F y) (hy : ∀ i, pencilOp D y i y = 0)
    (he : p (e none) = y) (hl : ∀ i, p (e (some i)) = b (.inr i) + b (.inl i) * y) :
    insertRoot F y ⊓ stationary (pencilOp D y) ≤ coords p := by
  let A (i : Fin n) := D (.inl i)
  let B (i : Fin n) := D (.inr i)
  let u (i : Fin n) := b (.inl i)
  let v (i : Fin n) := b (.inr i)
  have hr := rational_integrals (A := A) (B := B) (a := u) (b := v) ht
    (fun i => hm (.inl i)) (fun i => hm (.inr i))
    (fun i j => hd (.inl i) (.inl j)) (fun i j => hd (.inl i) (.inr j))
    (fun i j => hd (.inr i) (.inr j))
    (by simp [A,u,hc,Pi.single_apply]) (by simp [B,v,hc,Pi.single_apply])
    (by simp [A,v,hc]) (by simp [B,u,hc])
    (fun i => hf (.inl i)) (fun i => hf (.inr i)) hy
  change insertRoot F y ⊓ stationary (pencilOp D y) =
    pointField (F ⊓ (stationary A ⊓ stationary B)) u v y at hr
  rw [hr]
  refine generated_le ?_ ?_
  · intro x hx
    apply hk
    rintro (i|i)
    · exact hx.2.1 i
    · exact hx.2.2 i
  · rintro _ (rfl|⟨i,rfl⟩)
    · rw [← he]
      exact in_coords p _
    · change v i + y * u i ∈ coords p
      rw [mul_comm,show v i + u i * y = p (e (some i)) from (hl i).symm]
      exact in_coords p _

end Ivrii.Formal.NullArc
