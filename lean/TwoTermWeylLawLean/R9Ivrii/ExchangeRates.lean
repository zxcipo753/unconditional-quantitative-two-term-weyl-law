module
public import TwoTermWeylLawLean.R9Ivrii.DiagonalSymmetry
public import TwoTermWeylLawLean.R9Ivrii.SecantDescent

/-! ## Endpoint exchange fixes both line derivatives and reverses the transverse rate -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.SeriesChart
open Transport
variable {K M : Type} [Field K] [Field M] {D : Derivation ℤ K K}
    (J : SeriesChart D M) {a b : PowerSeries K} {l r : M}

theorem rise_swap (z : M) : J.rise (J.swap z) = J.swap (J.fall z) := by
  have he (p) : J.rise (J.swap (J.ι p)) = J.swap (J.fall (J.ι p)) := by
    rw [J.flip,rise_apply,fall_apply,J.hd,J.vd,J.hd,J.vd,rev_horizontal,rev_derivative,
      map_neg,← sub_eq_add_neg,map_sub,J.flip,J.flip]
  obtain ⟨p,q,_,rfl⟩ := J.frac z
  rw [map_div₀,Derivation.leibniz_div,Derivation.leibniz_div,he,he]
  simp only [smul_eq_mul,map_mul,map_pow,map_inv₀,map_sub]

theorem fall_swap (z : M) : J.fall (J.swap z) = J.swap (J.rise z) := by
  rw [← J.invol (J.fall (J.swap z)),← J.rise_swap,J.invol]

theorem exchange (W : EndpointFrame J.rise J.fall (J.ι a) (J.ι b) l r)
    (ha : rev a = a) (hb : rev b = b) (z : M) :
    W.plane.A (J.swap z) = J.swap (W.plane.A z) ∧
      W.plane.B (J.swap z) = J.swap (W.plane.B z) := by
  apply W.chain
  · rw [J.rise_swap,(W.formulas z).2,map_add,map_mul,map_mul,
      ← J.rise_swap,← J.rise_swap,J.flip,J.flip,ha,hb]
    rfl
  · rw [J.fall_swap,(W.formulas z).1,map_add,map_mul,map_mul,
      ← J.fall_swap,← J.fall_swap,J.flip,J.flip,ha,hb]
    rfl

theorem rates [CharZero K] (W : EndpointFrame J.rise J.fall (J.ι a) (J.ι b) l r)
    (ha : rev a = a) (hc : D (constantCoeff a) ≠ 0) :
    J.LogSlope (J.t • W.plane.D l) (D (constantCoeff a))⁻¹ ∧
      J.LogSlope (J.t • W.plane.D r) (-(D (constantCoeff a))⁻¹) := by
  have h1 : J.Res (J.rise (J.ι a)) (D (constantCoeff a)) := by
    rw [rise_apply,J.hd,J.vd]
    simpa only [center_horizontal,even_derivative ha,add_zero]
      using (J.center (horizontal D a)).add (J.center (d⁄dX a))
  have h2 : J.Res (J.fall (J.ι a)) (D (constantCoeff a)) := by
    rw [fall_apply,J.hd,J.vd]
    simpa only [center_horizontal,even_derivative ha,sub_zero]
      using (J.center (horizontal D a)).sub (J.center (d⁄dX a))
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨_,p,rfl,_⟩
    change J.Res (J.t * W.plane.D l (J.ι p)) 0
    rw [W.left_pencil,rise_apply J (J.ι p),J.hd,J.vd]
    exact ((h1.inv hc).reg.mul ((J.center _).reg.add (J.center _).reg)).vanish
  · change J.Res (J.t * W.plane.D l J.t / J.t) _
    rw [mul_div_cancel_left₀ _ J.t_ne,W.left_pencil,J.rise_t,mul_one]
    exact h1.inv hc
  · rintro _ ⟨_,p,rfl,_⟩
    change J.Res (J.t * W.plane.D r (J.ι p)) 0
    rw [W.right_pencil,fall_apply J (J.ι p),J.hd,J.vd]
    exact ((h2.inv hc).reg.mul ((J.center _).reg.sub (J.center _).reg)).vanish
  · change J.Res (J.t * W.plane.D r J.t / J.t) _
    rw [mul_div_cancel_left₀ _ J.t_ne,W.right_pencil,J.fall_t,mul_neg,mul_one]
    exact (h2.inv hc).neg

end Ivrii.Formal.SeriesChart
