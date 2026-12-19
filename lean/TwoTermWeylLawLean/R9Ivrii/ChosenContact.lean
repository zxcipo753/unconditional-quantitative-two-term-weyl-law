module
public import TwoTermWeylLawLean.R9Ivrii.ArcExtension

/-! ## Continuing the reflected arc when its chosen height is a power series -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K M : Type} [Field K] [Field M] [Algebra ℝ K]
    [Algebra (PowerSeries K) M] {e : Axes n} {q u v : Axis n → M}

variable [Algebra ℝ M] [IsScalarTower ℝ (PowerSeries K) M]
    {P : MvPolynomial (Axis n) ℝ}

theorem Realizes.with_height (h : Realizes K e q u) (o : Origin K M)
    (hn : 1 ≤ n) {y : PowerSeries K} (hy : algebraMap (PowerSeries K) M y = q (e none)) (hz : MvPolynomial.aeval q P = 0)
    (hr : ∀ x : coords q, x ^ 2 ≠ -1)
    (hw : gradient P q ⬝ᵥ gradient P q ≠ 0)
    (hb : bounce (gradient P q) u = (gradient P q ⬝ᵥ gradient P q) • v) :
    Realizes K e q v ∧ ∀ i, ∃ t : PowerSeries K, algebraMap (PowerSeries K) M t = q i := by
  obtain ⟨a,b,hg,hl,d,hd,rfl⟩ := h
  have hne : gradient P q ≠ 0 := fun he => hw (by rw [he,zero_dotProduct])
  let x := foot e b + y • vector e a
  have hx (i) : algebraMap (PowerSeries K) M (x i) = q i := by
    simp only [x,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,hy]
    exact series_line hl i
  have he : offset e (constantCoeff ∘ x) (constantCoeff ∘ a) = constantCoeff ∘ b := by
    funext i
    simp [x,offset,side,foot,vector,mul_comm]
  rw [← he] at hg
  obtain ⟨f,hf'⟩ := position_rank e hz hne
  have hq (i) : o.Res (q i) ((constantCoeff ∘ x) i) := by
    rw [← hx i]
    exact o.series _
  have hf := faithful hn hf' hr hq hg
  obtain ⟨c,s,hs,hc,hg'⟩ := continue_arc hf hx hg hz hw
  refine ⟨⟨c,offset e x c,?_,?_,?_,?_,?_⟩,fun i => ⟨_,hx i⟩⟩
  · rwa [map_offset]
  · rw [map_offset,show algebraMap (PowerSeries K) M ∘ x = q from funext hx]
  · exact (gradient P q ⬝ᵥ gradient P q)⁻¹ * (d * algebraMap (PowerSeries K) M s)
  · exact mul_ne_zero (inv_ne_zero hw) (mul_ne_zero hd (hs.map _).ne_zero)
  · have ht := map_projective (algebraMap (PowerSeries K) M) hc
    rw [map_gradient (fun r => (IsScalarTower.algebraMap_apply ℝ (PowerSeries K) M r).symm),
      show algebraMap (PowerSeries K) M ∘ x = q from funext hx] at ht
    rw [bounce_smul,ht] at hb
    rw [mul_smul,mul_smul,hb,inv_smul_smul₀ hw]

end Ivrii.Formal.NullArc
