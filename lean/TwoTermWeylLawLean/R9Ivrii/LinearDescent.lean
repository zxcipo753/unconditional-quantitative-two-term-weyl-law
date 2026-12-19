module
public import TwoTermWeylLawLean.R9Ivrii.DifferentialFrame

/-! ## Descent of a uniquely determined linear system to a subfield -/

public section
noncomputable section
namespace Ivrii.Formal

variable {L I J : Type} [Field L] [Fintype I] [Fintype J] {F : Subfield L}

theorem field_projection (F : Subfield L) :
    ∃ π : L →ₗ[F] L, (∀ x, π x ∈ F) ∧ ∀ x ∈ F, π x = x := by
  let e := Algebra.linearMap F L
  obtain ⟨p,hp⟩ := e.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F L).injective)
  refine ⟨e.comp p,fun x => (p x).2,fun x hx => ?_⟩
  exact congrArg e (DFunLike.congr_fun hp (⟨x,hx⟩ : F))

theorem linear_descent [DecidableEq J] {A : I → J → L} {u : J → L}
    (ha : ∀ i j, A i j ∈ F) (hb : ∀ i, ∑ j, A i j * u j ∈ F)
    (hr : ∀ j : J, ∃ w : I → L, ∀ k : J,
      ∑ i, w i * A i k = if k = j then 1 else 0) :
    ∀ j, u j ∈ F := by
  classical
  obtain ⟨π,hπ,he⟩ := field_projection F
  have h0 (i : I) : ∑ j, A i j * π (u j) = ∑ j, A i j * u j := by
    conv_rhs => rw [← he _ (hb i),map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact (π.map_smul (⟨_,ha i j⟩ : F) (u j)).symm
  intro j
  obtain ⟨w,hw⟩ := hr j
  have hd (v : J → L) : ∑ i, w i * (∑ k, A i k * v k) = v j := by
    simp only [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hw]
    simp
  have eq : π (u j) = u j := by
    change (fun k => π (u k)) j = u j
    exact (hd (fun k => π (u k))).symm.trans
      ((Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (h0 i)).trans (hd u))
  exact eq ▸ hπ (u j)

end Ivrii.Formal
