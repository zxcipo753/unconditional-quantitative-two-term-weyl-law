module
public import TwoTermWeylLawLean.R9Ivrii.ArcLineRoot

/-! ## All sheets of a regular noncircular mirror lift without ramification

There is no choice of a new point in this assertion. The prescribed point
in the ambient extension is obtained from power series over the original
coefficient field. The normal and its nonzero scalar functions specialize
faithfully. -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K M : Type} [Field K] [Field M] [Algebra ℝ K] [Algebra ℝ M]
    [Algebra (PowerSeries K) M] [IsScalarTower ℝ (PowerSeries K) M]
    {e : Axes n} {a b : Fin n → PowerSeries K} {q : Axis n → M}
    {P : MvPolynomial (Axis n) ℝ} (o : Origin K M)

theorem finite_contact (hn : 1 ≤ n) (hp : NonCircular P)
    (hz : MvPolynomial.aeval q P = 0) (hd : gradient P q ≠ 0)
    (hr : ∀ x : coords q, x ^ 2 ≠ -1)
    (h : Generic (constantCoeff ∘ a) (constantCoeff ∘ b))
    (hl : offset e q (algebraMap (PowerSeries K) M ∘ a) = algebraMap (PowerSeries K) M ∘ b) :
    ∃ x : Axis n → PowerSeries K, (∀ i, algebraMap (PowerSeries K) M (x i) = q i) ∧
      offset e (constantCoeff ∘ x) (constantCoeff ∘ a) = constantCoeff ∘ b ∧
      Faithful o (coords q) e (constantCoeff ∘ a) := by
  have hu := regular_lead e hn hp h
  have h0 := line_root hl hz
  obtain ⟨t,ht⟩ := o.integral (Origin.integral_root hu h0)
  obtain ⟨f,hf⟩ := position_rank e hz hd
  obtain ⟨hq,he⟩ := point_residue hl ht
  have h' := faithful hn hf hr hq (he.symm ▸ h : Generic (constantCoeff ∘ a)
    (offset e (foot e (constantCoeff ∘ b) + t • vector e (constantCoeff ∘ a)) (constantCoeff ∘ a)))
  have hs := h'.linear (gradient_mem P q)
    (fun i => Origin.polynomial o.real hq (MvPolynomial.pderiv i P)) hd
  obtain ⟨y,hy,hy0⟩ := ht.lift hu h0 (by rw [derivative_value]; exact hs)
  let x := foot e b + y • vector e a
  have hx (i) : algebraMap (PowerSeries K) M (x i) = q i := by
    simp only [x,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,hy]
    exact series_line hl i
  refine ⟨x,hx,?_,h'⟩
  have hh : constantCoeff ∘ x = foot e (constantCoeff ∘ b) + t • vector e (constantCoeff ∘ a) := by
    funext i
    simp only [Function.comp_apply,x,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,
      map_mul,hy0,map_foot,map_vector]
  rwa [hh]

end Ivrii.Formal.NullArc
