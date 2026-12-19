module
public import TwoTermWeylLawLean.R9Ivrii.FourLight

/-! # Curvature in a coordinate slice of the incident line space -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.LineSystem

variable {n : ℕ} {L : Type} [Field L] {D : Vars n → Derivation ℤ L L}
  {c : Vars n → L} {E : Subfield L} {y : L}

theorem affine_mem (h : LineSystem D c E) (hy : ∀ i, D i y ∈ stationary D) : y ∈ E := by
  let s := ∑ i, D i y * c i
  have hs : s ∈ E := E.sum_mem fun i _ => E.mul_mem (h.constants (hy i)) (h.mem i)
  have ht : y - s ∈ stationary D := by
    have hzero (i k) : D k (D i y) = 0 := hy i k
    rintro (j|j) <;>
      simp [s, map_sum, Derivation.leibniz, smul_eq_mul, h.coord, hzero, Pi.single_apply]
  simpa using E.add_mem (h.constants ht) hs

theorem curved [CharZero L] (h : LineSystem D c E) (ho : y ∉ E)
    (hp : ∀ i, pencilOp D y i y = 0) :
    ∃ i : Fin n, D (.inr i) y ≠ 0 ∧ D (.inr i) (D (.inr i) y) ≠ 0 := by
  let A := fun j => D (.inl j)
  let B := fun j => D (.inr j)
  let p := fun j => B j y
  have ha (j) : A j y = y * p j := sub_eq_zero.mp (hp j)
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! hz
    apply ho
    apply h.constants
    rintro (j|j)
    · change A j y = 0
      rw [ha,hz,mul_zero]
    · exact hz j
  refine ⟨i,hi,?_⟩
  change B i (p i) ≠ 0
  intro hz
  have hab (j k) : A j (p k) = y * B k (p j) + p j * p k := by
    rw [show A j (p k) = B k (A j y) from h.comm _ _ _,ha,Derivation.leibniz]
    rfl
  have hbi (j) : B i (p j) = 0 := by
    have he := h.comm (.inr i) (.inl j) (p i)
    change B i (A j (p i)) = A j (B i (p i)) at he
    have hm : B i (B i (p j)) = 0 := by
      rw [show B i (p j) = B j (p i) from h.comm _ _ _,
        show B i (B j (p i)) = B j (B i (p i)) from h.comm _ _ _,hz,map_zero]
    rw [hz,map_zero,hab,map_add,Derivation.leibniz,Derivation.leibniz,hm,hz,smul_zero,
      smul_zero,zero_add,zero_add,smul_eq_mul,smul_eq_mul,show B i y = p i from rfl,
      mul_comm (B i (p j)), ← two_mul] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left two_ne_zero)).resolve_left hi
  have hb (j k) : B k (p j) = 0 := by
    have he := h.comm (.inr k) (.inl j) (p i)
    change B k (A j (p i)) = A j (B k (p i)) at he
    have hk : B k (p i) = 0 := (h.comm _ _ _).trans (hbi k)
    rw [hk,map_zero,hab,hbi,mul_zero,zero_add,Derivation.leibniz,hk,smul_zero,zero_add,
      smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hi
  have hap (j k) : A j (p k) = p j * p k := by rw [hab,hb,mul_zero,zero_add]
  let u := (p i)⁻¹
  have hau (j) : A j u = -(p j * u) := by
    unfold u
    rw [Derivation.leibniz_inv,hap,smul_eq_mul]
    field_simp
  have hbu (j) : B j u = 0 := by
    rw [show u = (p i)⁻¹ from rfl,Derivation.leibniz_inv,hb,smul_zero]
  have hr (j) : p j * u ∈ stationary D := by
    rintro (k|k)
    · change A k (p j * u) = 0
      rw [Derivation.leibniz,hap,hau,smul_eq_mul,smul_eq_mul]
      ring
    · change B k (p j * u) = 0
      rw [Derivation.leibniz,hb,hbu,smul_zero,smul_zero,zero_add]
  have hu : u ∈ E := by
    apply h.affine_mem
    rintro (k|k)
    · change A k u ∈ _
      rw [hau]
      exact (stationary D).neg_mem (hr k)
    · change B k u ∈ _
      rw [hbu]
      exact (stationary D).zero_mem
  have hyu : y * u ∈ E := by
    apply h.affine_mem
    rintro (k|k)
    · change A k (y * u) ∈ _
      rw [Derivation.leibniz,hau,ha,smul_eq_mul,smul_eq_mul,
        show y * -(p k * u) + u * (y * p k) = 0 by ring]
      exact (stationary D).zero_mem
    · change B k (y * u) ∈ _
      rw [Derivation.leibniz,hbu,smul_zero,zero_add,smul_eq_mul,mul_comm]
      exact hr k
  exact ho (by simpa only [mul_div_cancel_right₀ _ (show u ≠ 0 from inv_ne_zero hi)]
    using E.div_mem hyu hu)

end Ivrii.Formal.LineSystem
