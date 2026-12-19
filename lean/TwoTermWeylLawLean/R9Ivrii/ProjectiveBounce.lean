module
public import TwoTermWeylLawLean.R9Ivrii.FiniteContact

/-! ## Polynomial reflection before projective normalization -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {I S A : Type} [Fintype I] [CommRing S] [CommRing A]

def bounce (N v : I → S) := (N ⬝ᵥ N) • v - (2 * (N ⬝ᵥ v)) • N

theorem bounce_dot (N v : I → S) : N ⬝ᵥ bounce N v = -(N ⬝ᵥ N) * (N ⬝ᵥ v) := by
  simp only [bounce,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  ring

theorem bounce_symm (N u v : I → S) : bounce N u ⬝ᵥ v = u ⬝ᵥ bounce N v := by
  simp only [bounce,sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm u N]
  ring

theorem bounce_twice (N v : I → S) : bounce N (bounce N v) = (N ⬝ᵥ N) ^ 2 • v := by
  rw [bounce,bounce_dot]
  funext i
  simp only [bounce,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem bounce_norm (N v : I → S) :
    bounce N v ⬝ᵥ bounce N v = (N ⬝ᵥ N) ^ 2 * (v ⬝ᵥ v) := by
  rw [bounce_symm,bounce_twice,dotProduct_smul,smul_eq_mul]

theorem bounce_smul (N v : I → S) (c : S) : bounce N (c • v) = c • bounce N v := by
  funext i
  simp only [bounce,dotProduct_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem bounce_scale (N v : I → S) (c : S) : bounce (c • N) v = c ^ 2 • bounce N v := by
  funext i
  simp only [bounce,smul_dotProduct,dotProduct_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem map_bounce (f : S →+* A) (N v : I → S) :
    f ∘ bounce N v = bounce (f ∘ N) (f ∘ v) := by
  funext i
  simp [bounce,dotProduct,map_ofNat]

variable {K : Type} [Field K] {T : Subfield K} {N v : I → K}

theorem bounce_mem (hN : ∀ i, N i ∈ T) (hv : ∀ i, v i ∈ T) (i : I) :
    bounce N v i ∈ T := by
  have h1 : N ⬝ᵥ N ∈ T := T.sum_mem fun j _ => T.mul_mem (hN j) (hN j)
  have h2 : N ⬝ᵥ v ∈ T := T.sum_mem fun j _ => T.mul_mem (hN j) (hv j)
  exact T.sub_mem (T.mul_mem h1 (hv i)) (T.mul_mem (T.mul_mem (by norm_num) h2) (hN i))

theorem bounce_ne (hN : N ⬝ᵥ N ≠ 0) (hv : v ≠ 0) : bounce N v ≠ 0 := by
  intro he
  apply smul_ne_zero (pow_ne_zero 2 hN) hv
  rw [← bounce_twice,he]
  simp [bounce]

end Ivrii.Formal.NullArc
