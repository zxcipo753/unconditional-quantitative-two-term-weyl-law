module

public import TwoTermWeylLawLean.TrialRank

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Weyl.Jet.Tri

open Variation TrivSqZeroExt

variable {d k : ℕ}

abbrev R := DualNumber ℝ
abbrev Z (d : ℕ) := V d × V d

def mul (a : R) (u : Z d) : Z d := (a.fst • u.1, a.fst • u.2 + a.snd • u.1)
def dot (u v : Z d) : R := (⟪u.1,v.1⟫, ⟪u.1,v.2⟫ + ⟪u.2,v.1⟫)

theorem dot_comm (u v : Z d) : dot u v = dot v u := by
  apply TrivSqZeroExt.ext
  · exact real_inner_comm _ _
  · simp only [dot,snd_mk,real_inner_comm v.1 u.2,real_inner_comm v.2 u.1,add_comm]

theorem dot_add (u v w : Z d) : dot (u + v) w = dot u w + dot v w := by
  apply TrivSqZeroExt.ext
  · rw [fst_add]
    exact inner_add_left _ _ _
  · rw [snd_add]
    simp only [dot,snd_mk,Prod.fst_add,Prod.snd_add,inner_add_left]
    ring

theorem dot_sub (u v w : Z d) : dot (u - v) w = dot u w - dot v w := by
  apply TrivSqZeroExt.ext
  · rw [fst_sub]
    exact inner_sub_left _ _ _
  · rw [snd_sub]
    simp only [dot,snd_mk,Prod.fst_sub,Prod.snd_sub,inner_sub_left]
    ring

theorem dot_add' (u v w : Z d) : dot u (v + w) = dot u v + dot u w := by
  rw [dot_comm,dot_add,dot_comm v,dot_comm w]

theorem dot_sub' (u v w : Z d) : dot u (v - w) = dot u v - dot u w := by
  rw [dot_comm,dot_sub,dot_comm v,dot_comm w]

theorem dot_mul (a : R) (u v : Z d) : dot (mul a u) v = a * dot u v := by
  apply TrivSqZeroExt.ext
  · rw [fst_mul]
    exact real_inner_smul_left _ _ _
  · rw [DualNumber.snd_mul]
    simp only [dot,mul,fst_mk,snd_mk,inner_add_left,real_inner_smul_left]
    ring

@[simp] theorem dot_zero (u : Z d) : dot u 0 = 0 := by
  apply TrivSqZeroExt.ext <;> simp [dot]

@[simp] theorem zero_dot (u : Z d) : dot 0 u = 0 := by rw [dot_comm,dot_zero]

theorem twice_cancel {x : R} (h : x + x = 0) : x = 0 := by
  have hf := congrArg fst h
  have hs := congrArg snd h
  simp only [fst_add,snd_add,fst_zero,snd_zero] at hf hs
  apply TrivSqZeroExt.ext <;> simp only [fst_zero,snd_zero] <;> linarith

/-- Data of a formal triangle over the dual numbers. -/
structure Shape (f g h : R) (u w v : Z d) : Prop where
  unitU : dot u u = 1
  unitW : dot w w = 1
  unitV : dot v v = 1
  close : mul f u + mul g w + mul h v = 0
  total : IsUnit (f + g + h)

/-- First variation equations in the direction of a possibly moving parameter. -/
structure Motion (f g h : R) (u w v A B C U W V' : Z d) (F G H : R) : Prop where
  Aeq : dot v A = dot u A
  Beq : dot u B = dot w B
  Ceq : dot w C = dot v C
  Ueq : dot U u = 0
  Weq : dot W w = 0
  Veq : dot V' v = 0
  AB : B - A = mul f U + mul F u
  BC : C - B = mul g W + mul G w
  CA : A - C = mul h V' + mul H v

variable {f g h F G H : R} {u w v A B C U W V' : Z d}

theorem Shape.rotate (s : Shape f g h u w v) : Shape g h f w v u := by
  refine ⟨s.unitW,s.unitV,s.unitU,?_,?_⟩
  · rw [add_comm,← add_assoc,s.close]
  · rw [add_comm,← add_assoc]; exact s.total

theorem Motion.rotate (m : Motion f g h u w v A B C U W V' F G H) :
    Motion g h f w v u B C A W V' U G H F :=
  ⟨m.Beq,m.Ceq,m.Aeq,m.Weq,m.Veq,m.Ueq,m.BC,m.CA,m.AB⟩

theorem Motion.length (m : Motion f g h u w v A B C U W V' F G H)
    (s : Shape f g h u w v) : F = dot w B - dot u A := by
  have e := congrArg (fun p => dot p u) m.AB
  rw [dot_sub,dot_add,dot_mul,dot_mul,m.Ueq,s.unitU,dot_comm B,dot_comm A,
    m.Beq,mul_zero,zero_add,mul_one] at e
  exact e.symm

theorem Shape.cosine (s : Shape f g h u w v) :
    2*f*g*dot u w = h^2 - f^2 - g^2 := by
  have he := eq_neg_of_add_eq_zero_left s.close
  have h1 := congrArg (fun p => dot p p) he
  have hn (z : Z d) : dot (-z) (-z) = dot z z := by
    rw [← zero_sub z,dot_sub,zero_dot,dot_sub',dot_zero,zero_sub,zero_sub,neg_neg]
  rw [hn,dot_add,dot_add',dot_add']
    at h1
  have hm (a b : R) (x y : Z d) : dot (mul a x) (mul b y) = a * (b * dot y x) := by
    rw [dot_mul,dot_comm,dot_mul]
  simp only [hm,s.unitU,s.unitW,s.unitV,dot_comm w u] at h1
  linear_combination h1

def form (f g h a b c : R) :=
  g * (f+h-g) * a + h * (g+f-h) * b + f * (h+g-f) * c

/-- Holding the middle vertex fixed kills the weighted form. -/
theorem Motion.fixed (m : Motion f g h u w v A B C U W V' F G H)
    (s : Shape f g h u w v) (hb : B = 0) (hk : dot (U-W) (u+w) = 0) :
    form f g h (dot u A) (dot w B) (dot v C) = 0 := by
  have ha := congrArg (fun p => dot p A) s.close
  have hc := congrArg (fun p => dot p C) s.close
  have h1 := congrArg (fun p => dot p w) m.AB
  have h2 := congrArg (fun p => dot p u) m.BC
  simp only [dot_add,dot_mul,zero_dot,m.Aeq,m.Ceq] at ha hc
  rw [dot_sub,hb,zero_dot,dot_comm A,dot_add,dot_mul,dot_mul,m.length s,hb,dot_zero] at h1
  rw [dot_sub,hb,zero_dot,dot_comm C,dot_add,dot_mul,dot_mul,m.rotate.length s.rotate,
    hb,dot_zero,dot_comm w u] at h2
  rw [dot_sub,dot_add',dot_add',m.Ueq,m.Weq] at hk
  have h3 : (f+h+g*dot u w)*dot u A + (g+h+f*dot u w)*dot v C = 0 := by
    linear_combination ha + hc + g*h1 - f*h2 + f*g*hk
  apply s.total.mul_right_cancel
  rw [zero_mul,form,hb,dot_zero]
  linear_combination 2*f*g*h3 - (g*dot u A + f*dot v C)*s.cosine

end Weyl.Jet.Tri
