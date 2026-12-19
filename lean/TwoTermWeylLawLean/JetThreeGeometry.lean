module

public import TwoTermWeylLawLean.JetThreeExterior

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Weyl.Jet.Tri

open Variation TrivSqZeroExt

variable {d k : ℕ}

theorem real_cosine {f g h : R} {u w v : Z d} (s : Shape f g h u w v) :
    2*f.fst*g.fst*⟪u.1,w.1⟫ = h.fst^2 - f.fst^2 - g.fst^2 := by
  have hc := congrArg fst s.cosine
  rw [show (2 : R) = 1+1 from one_add_one_eq_two.symm] at hc
  simp only [sq,fst_mul,fst_sub,fst_add,fst_one] at hc
  rw [one_add_one_eq_two] at hc
  simpa only [sq,dot,fst_mk] using hc

theorem strict_side {f g h : ℝ} {u w : V d} (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hu : ⟪u,u⟫ = 1) (hw : ⟪w,w⟫ = 1) (hn : u - w ≠ 0)
    (hc : 2*f*g*⟪u,w⟫ = h^2 - f^2 - g^2) : 0 < g+f-h := by
  have hj := real_inner_self_pos.mpr hn
  rw [inner_sub_left,inner_sub_right,inner_sub_right,hu,hw,real_inner_comm u w] at hj
  have hlt : 0 < (g+f-h)*(g+f+h) := by
    have hpos := mul_pos (mul_pos hf hg) hj
    linarith
  exact pos_of_mul_pos_left hlt (by positivity)

theorem strict_angle {f g h r : ℝ} (hf : 0 < f) (hg : 0 < g)
    (h1 : 0 < f+h-g) (h2 : 0 < h+g-f)
    (hc : 2*f*g*r = h^2 - f^2 - g^2) : 0 < 1+r := by
  apply pos_of_mul_pos_right _ (show 0 ≤ 2*f*g by positivity)
  linarith [mul_pos h1 h2]

variable {A B C u w v : Pt d} {f g h : Lines d → ℝ}

theorem Triple.base_relation (t : Triple A B C u w v f g h) (x : Lines d) :
    weight (g 0) (f 0) (h 0) * alpha u A x + weight (h 0) (g 0) (f 0) * alpha w B x +
    weight (f 0) (h 0) (g 0) * alpha v C x = 0 :=
  form_fst (t.relation 0 (x,0))

theorem Triple.projection (t : Triple A B C u w v f g h) (x y : Lines d)
    (hx : der A x 0 = 0) (hy : der A y 0 = v 0 + u 0) :
    weight (f 0) (h 0) (g 0) * ⟪der u x 0,der A y 0⟫ =
      -(f 0+g 0+h 0)*alpha u A y*alpha w B x := by
  have s := t.shape 0
  have m := t.motion 0 (x,0)
  have hu : ⟪u 0,u 0⟫ = 1 := t.ab.unit.1
  have hv : ⟪der u x 0,u 0⟫ = 0 := congrArg fst m.Ueq
  have hb : ⟪u 0,der B x 0⟫ = alpha w B x := congrArg fst m.Beq
  have hc := congrArg (fun z => ⟪z.1,der B x 0⟫) s.close
  change ⟪f 0 • u 0 + g 0 • w 0 + h 0 • v 0,der B x 0⟫ = ⟪(0 : V d),der B x 0⟫ at hc
  simp only [inner_add_left,real_inner_smul_left,hb,inner_zero_left] at hc
  have hlen : der f x 0 = alpha w B x - alpha u A x := congrArg fst (m.length s)
  rw [show alpha u A x = 0 by rw [alpha,hx,inner_zero_right],sub_zero] at hlen
  have hB : der B x 0 - der A x 0 = f 0 • der u x 0 + der f x 0 • u 0 :=
    congrArg Prod.fst m.AB
  rw [hx,sub_zero,hlen] at hB
  have hB' := congrArg (fun z => ⟪v 0,z⟫) hB
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm (der u x 0) (v 0)] at hB'
  have he : 2 * h 0 * f 0 * ⟪v 0,u 0⟫ = g 0 ^ 2 - h 0 ^ 2 - f 0 ^ 2 :=
    real_cosine s.rotate.rotate
  have hA : alpha u A y = ⟪v 0,u 0⟫ + 1 := by
    rw [alpha,hy,inner_add_right,hu,real_inner_comm (v 0) (u 0)]
  rw [hy,inner_add_right,hv,add_zero,hA,weight]
  have hh := t.ca.pos
  apply mul_left_cancel₀ hh.ne'
  unfold alpha at *
  linear_combination (h 0+g 0-f 0)*hc - h 0*(h 0+g 0-f 0)*hB' +
    ⟪w 0,der B x 0⟫*he

theorem Triple.impossible (t : Triple A B C u w v f g h) : False := by
  have s := t.shape 0
  have h1 : 0 < f 0+h 0-g 0 :=
    strict_side t.ca.pos t.ab.pos t.bc.pos t.ca.unit.1 t.ab.unit.1 t.ma.nz
      (real_cosine s.rotate.rotate)
  have h2 : 0 < g 0+f 0-h 0 :=
    strict_side t.ab.pos t.bc.pos t.ca.pos t.ab.unit.1 t.bc.unit.1 t.mb.nz
      (real_cosine s)
  have h3 : 0 < h 0+g 0-f 0 :=
    strict_side t.bc.pos t.ca.pos t.ab.pos t.bc.unit.1 t.ca.unit.1 t.mc.nz
      (real_cosine s.rotate)
  obtain ⟨X,hX,hX'⟩ := t.lift 0 (dot_zero _) (tangent s.unitU s.unitW)
  obtain ⟨Y,hY,hY'⟩ := t.lift 0 (tangent s.unitV s.unitU) (dot_zero _)
  let x := X.1
  let y := Y.1
  have hx : der A x 0 = 0 := congrArg Prod.fst hX
  have hx' : der B x 0 = u 0 + w 0 := congrArg Prod.fst hX'
  have hy : der B y 0 = 0 := congrArg Prod.fst hY'
  have hy' : der A y 0 = v 0 + u 0 := congrArg Prod.fst hY
  have ha : 0 < alpha u A y := by
    rw [alpha,hy',inner_add_right,show ⟪u 0,u 0⟫ = 1 from t.ab.unit.1,
      real_inner_comm (v 0) (u 0),add_comm]
    exact strict_angle t.ca.pos t.ab.pos (by linarith : 0 < h 0+g 0-f 0)
      (by linarith) (real_cosine s.rotate.rotate)
  have hb : 0 < alpha w B x := by
    rw [alpha,hx',inner_add_right,show ⟪w 0,w 0⟫ = 1 from t.bc.unit.1,
      real_inner_comm (u 0) (w 0),add_comm]
    exact strict_angle t.ab.pos t.bc.pos h1 h3 (real_cosine s)
  have he := t.base_relation x
  have he' := t.base_relation y
  rw [show alpha u A x = 0 by rw [alpha,hx,inner_zero_right],mul_zero,zero_add] at he
  rw [show alpha w B y = 0 by rw [alpha,hy,inner_zero_right],mul_zero,add_zero] at he'
  exact exterior_contradiction h1 h2 h3 ha hb he he' (t.projection x y hx hy')
    (t.exterior x y hx hy)

end Weyl.Jet.Tri
