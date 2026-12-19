module
public import TwoTermWeylLawLean.R9Ivrii.ConjugatePreimage

/-! ## Two distinct pencil heights recover all phase derivatives of a common first integral -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {L : Type} [Field L] [CharZero L] {n : ℕ}
    {K H : Subfield L} {T : IntermediateField K L} [FiniteDimensional K T]
    {D : Vars n → Derivation ℤ L L} {σ : T →ₐ[K] AlgebraicClosure L}

theorem pencil_preimage_derivative (hK : DiffClosed D K) {y : T}
    (hH : DiffClosed (pencilOp D (y : L)) H) (hy : (y : L) ∈ H)
    (ha : IsAlgebraic H (σ y))
    (hne : σ y ≠ algebraMap L (AlgebraicClosure L) (y : L))
    {x : L} (hx : x ∈ preimageField H σ)
    (hp : ∀ i, pencilOp D (y : L) i x = 0) :
    ∀ j, D j x ∈ preimageField H σ := by
  let η := algebraMap L (AlgebraicClosure L)
  obtain ⟨z,hz,he⟩ := Subfield.mem_map.mp hx
  change (z : L) = x at he
  subst x
  have hz' : IsAlgebraic H (σ z) :=
    mem_algebraicClosure_iff.mp (Subfield.mem_comap.mp hz)
  choose W hw using fun j => extend_derivation (AlgebraicClosure L) (D j)
  have hpair (i : Fin n) :
      D (.inl i) (z : L) ∈ preimageField H σ ∧
      D (.inr i) (z : L) ∈ preimageField H σ := by
    obtain ⟨a,ha',hwa⟩ := embedding_derivative hK (.inl i) (hw _) σ z
    obtain ⟨b,hb',hwb⟩ := embedding_derivative hK (.inr i) (hw _) σ z
    have hab : a = y*b := by
      apply Subtype.ext
      rw [ha',IntermediateField.coe_mul,hb']
      exact sub_eq_zero.mp (hp i)
    have hd (v) : pencilOp W (η y) i (η v) = η (pencilOp D (y : L) i v) := by
      simp only [pencilOp_apply,η,hw,map_sub,map_mul]
    have halg := algebraic_derivative (hH i) hd hz'
    have he : pencilOp W (η y) i (σ z) = (σ y - η y) * σ b := by
      change W (.inl i) (σ z) - η y * W (.inr i) (σ z) = _
      refine (congrArg₂ (fun s t => s - η y * t) hwa.symm hwb.symm).trans ?_
      rw [hab,map_mul,sub_mul]
    have halg' : IsAlgebraic H ((σ y - η y) * σ b) := (congrArg (fun v => IsAlgebraic H v) he).mp halg
    have hm : IsAlgebraic H (η y) :=
      isAlgebraic_algebraMap (A := (AlgebraicClosure L)) (⟨_,hy⟩ : H)
    have hb : IsAlgebraic H (σ b) := by
      have hl := halg'.mul (ha.sub hm).inv
      rw [mul_comm _ (σ b),mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hne),mul_one] at hl
      exact hl
    rw [← ha',← hb',preimage_iff,preimage_iff,hab,map_mul]
    exact ⟨ha.mul hb,hb⟩
  rintro (i|i)
  · exact (hpair i).1
  · exact (hpair i).2

end Ivrii.Formal
