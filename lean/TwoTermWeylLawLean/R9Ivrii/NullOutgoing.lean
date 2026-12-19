module
public import TwoTermWeylLawLean.R9Ivrii.BounceResidue

/-! ## Recovery of the incident line from its reflected line and contact

The contact is algebraic over the outgoing line by transversality. Applying
reflection twice then recovers all the incoming slopes and intercepts. -/

public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K : Type} [Field K] {T : Subfield K} {a b c : Fin n → K}
    {e : Axes n} {s : K} {w z : Axis n → K}

theorem assemble_mem (e : Axes n) (ha : ∀ i, a i ∈ T) (hs : s ∈ T) (i : Axis n) :
    assemble e a s i ∈ T := by
  obtain ⟨_|j,rfl⟩ := e.surjective i <;> simp only [assemble_none,assemble_some]
  · exact hs
  · exact ha j

theorem unscale_mem (e : Axes n) (hs : s ≠ 0)
    (hv : ∀ i, (s • vector e a) i ∈ T) (j : Fin n) : a j ∈ T := by
  have h := T.div_mem (hv (e (some j))) (hv (e none))
  simpa [vector,mul_comm,hs] using h

theorem recover_slopes (hn : w ⬝ᵥ w ≠ 0) (hs : s ≠ 0)
    (he : bounce w (vector e a) = s • vector e c)
    (hw : ∀ i, w i ∈ T) (hc : ∀ i, c i ∈ T) (j : Fin n) : a j ∈ T := by
  have hv := bounce_mem hw (assemble_mem e hc T.one_mem)
  have ht := bounce_twice w (vector e a)
  rw [he,bounce_smul] at ht
  have hu : bounce w (vector e c) = ((w ⬝ᵥ w)^2 / s) • vector e a := by
    rw [div_eq_inv_mul,mul_smul,← ht,inv_smul_smul₀ hs]
  apply unscale_mem e (div_ne_zero (pow_ne_zero 2 hn) hs)
  rw [← hu]
  exact hv

theorem reflected_null (ha : cone a = 0) (hs : s ≠ 0)
    (he : bounce w (vector e a) = s • vector e c) : cone c = 0 := by
  have ht := bounce_norm w (vector e a)
  rw [he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,square_vector,square_vector,
    ha,mul_zero] at ht
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hs)).resolve_left hs

theorem reflected_transverse (hn : w ⬝ᵥ w ≠ 0) (ht : w ⬝ᵥ vector e a ≠ 0)
    (he : bounce w (vector e a) = s • vector e c) : w ⬝ᵥ vector e c ≠ 0 := by
  intro hz
  apply mul_ne_zero (neg_ne_zero.mpr hn) ht
  rw [← bounce_dot,he,dotProduct_smul,hz,smul_zero]

variable [Algebra ℝ K]

theorem generic_outgoing (h : Generic a (offset e z a))
    {P : MvPolynomial (Axis n) ℝ} (hp : MvPolynomial.aeval z P = 0)
    (hn : gradient P z ⬝ᵥ gradient P z ≠ 0) (ht : gradient P z ⬝ᵥ vector e a ≠ 0)
    (hs : s ≠ 0) (he : bounce (gradient P z) (vector e a) = s • vector e c) :
    Generic c (offset e z c) := by
  have h0 := reflected_null h.null hs he
  refine ⟨h0,fun r => ?_⟩
  let J := hull (short r c (offset e z c))
  have hc : ∀ i, c i ∈ J := short_left r _ h0
  have hb : ∀ i, offset e z c i ∈ J := short_right _ _ _
  have hj : coords z ≤ J :=
    transverse_hull (assemble_mem e hb J.zero_mem) (assemble_mem e hc J.one_mem)
      (on_line e z c) hp (reflected_transverse hn ht he)
  have hz (i) := hj (in_coords z i)
  have ha := recover_slopes hn hs he (fun i => hj (gradient_mem P z i)) hc
  apply (exchange (w := short r c (offset e z c)) (h.free r) rfl ?_).1
  rintro (i|i)
  · exact ha i.val
  · exact J.sub_mem (hz _) (J.mul_mem (ha i) (hz _))

end Ivrii.Formal.NullArc
