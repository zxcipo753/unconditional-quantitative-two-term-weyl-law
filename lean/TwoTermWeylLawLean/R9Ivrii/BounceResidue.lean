module
public import TwoTermWeylLawLean.R9Ivrii.ProjectiveBounce

/-! ## Every component of the reflected residual direction is nonzero -/

public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {K M : Type} [Field K] [Field M] [Algebra (PowerSeries K) M]
    {o : Origin K M} {n : ℕ} {T : Subfield M} {e : Axes n} {a : Fin n → K}
    {N v : Axis n → M} {w u : Axis n → K}

theorem Origin.bounce_res (hN : ∀ i, o.Res (N i) (w i)) (hv : ∀ i, o.Res (v i) (u i))
    (i : Axis n) : o.Res (bounce N v i) (bounce w u i) := by
  have h2 : o.Res 2 2 := by simpa only [one_add_one_eq_two] using o.one.add o.one
  exact ((Origin.dot hN hN).mul (hv i)).sub
    ((h2.mul (Origin.dot hN hv)).mul (hN i))

theorem Faithful.reflected (h : Faithful o T e a)
    (hm : ∀ i, N i ∈ T) (hN : ∀ i, o.Res (N i) (w i)) (hn : N ⬝ᵥ N ≠ 0)
    (i : Axis n) : bounce w (vector e a) i ≠ 0 := by
  let v : Axis n → M := Pi.single i 1
  let u : Axis n → K := Pi.single i 1
  have hv (j) : v j ∈ T := by
    simp only [v,Pi.single_apply]
    split <;> simp
  have hr (j) : o.Res (v j) (u j) := by
    simp only [v,u,Pi.single_apply]
    split
    · exact o.one
    · exact o.zero
  have hne : v ≠ 0 := fun hz => one_ne_zero (by simpa [v] using congrFun hz i : (1 : M) = 0)
  have ht := h.linear (bounce_mem hm hv) (Origin.bounce_res hN hr) (bounce_ne hn hne)
  rwa [bounce_symm,single_dotProduct,one_mul] at ht

theorem Faithful.normal_square (h : Faithful o T e a)
    (hm : ∀ i, N i ∈ T) (hN : ∀ i, o.Res (N i) (w i)) (hn : N ⬝ᵥ N ≠ 0) :
    w ⬝ᵥ w ≠ 0 :=
  h.scalar (T.sum_mem fun i _ => T.mul_mem (hm i) (hm i)) (Origin.dot hN hN) hn

end Ivrii.Formal.NullArc
