module

public import TwoTermWeylLawLean.JetThreeForm

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Weyl.Jet.Tri

open Variation TrivSqZeroExt

variable {d k : ℕ}

def weight (a b c : ℝ) := a * (b+c-a)

theorem form_fst {f g h a b c : R} (e : form f g h a b c = 0) :
    weight g.fst f.fst h.fst * a.fst + weight h.fst g.fst f.fst * b.fst +
    weight f.fst h.fst g.fst * c.fst = 0 := by
  have h' := congrArg fst e
  simp only [form,fst_mul,fst_add,fst_sub,fst_zero] at h'
  exact h'

theorem form_snd {f g h a b c : R} (e : form f g h a b c = 0) :
    weight g.fst f.fst h.fst * a.snd + weight h.fst g.fst f.fst * b.snd +
    weight f.fst h.fst g.fst * c.snd +
    (g.snd * (f.fst+h.fst-g.fst) + g.fst * (f.snd+h.snd-g.snd)) * a.fst +
    (h.snd * (g.fst+f.fst-h.fst) + h.fst * (g.snd+f.snd-h.snd)) * b.fst +
    (f.snd * (h.fst+g.fst-f.fst) + f.fst * (h.snd+g.snd-f.snd)) * c.fst = 0 := by
  have h' := congrArg snd e
  simp only [form,DualNumber.snd_mul,snd_add,snd_sub,fst_mul,fst_add,fst_sub,snd_zero] at h'
  unfold weight
  linear_combination h'

/-- Antisymmetrizing the first variation of the vanishing form gives a
nonzero product of the three strict triangle inequalities. -/
theorem exterior_contradiction {f g h a b c e D : ℝ}
    (h1 : 0 < f+h-g) (h2 : 0 < g+f-h) (h3 : 0 < h+g-f)
    (ha : 0 < a) (hb : 0 < b)
    (hx : weight h g f * b + weight f h g * c = 0)
    (hy : weight g f h * a + weight f h g * e = 0)
    (hd : weight f h g * D = -(f+g+h)*a*b)
    (hz : (weight g f h + weight h g f + weight f h g) * D +
      2 * ((g+h-f)*a*b - (f+g-h)*a*c - (f+h-g)*b*e) = 0) : False := by
  have hzero : 3 * a * b * (f+h-g) * (g+f-h) * (h+g-f) = 0 := by
    unfold weight at *
    linear_combination -f*(h+g-f)*hz + (g*(f+h-g)+h*(g+f-h)+f*(h+g-f))*hd -
      2*(f+g-h)*a*hx - 2*(f+h-g)*b*hy
  exact (show 0 < 3 * a * b * (f+h-g) * (g+f-h) * (h+g-f) by
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) ha) hb) h1) h2) h3).ne' hzero

variable {A B C u w v : Pt d} {f g h : Lines d → ℝ}

def alpha (u A : Pt d) (x : Lines d) := ⟪u 0,der A x 0⟫
def mixed (u A : Pt d) (x y : Lines d) := (momentum x (y,0) u A).snd

theorem mixed_eq (u A : Pt d) (x y : Lines d) :
    mixed u A x y = ⟪u 0,der (der A y) x 0⟫ + ⟪der u x 0,der A y 0⟫ := by
  rw [mixed,momentum,derivative_eq]
  rfl

theorem delta_symm (hf : ContDiff ℝ ∞ f) (x y : Lines d) :
    (delta x f (y,0)).snd = (delta y f (x,0)).snd := by
  rw [delta,delta,derivative_eq,derivative_eq]
  exact congrArg (fun g => g 0) (der_symm hf x y)

theorem Triple.exterior (t : Triple A B C u w v f g h) (x y : Lines d)
    (hx : der A x 0 = 0) (hy : der B y 0 = 0) :
    let D := ⟪der u x 0,der A y 0⟫
    let a := alpha u A y
    let b := alpha w B x
    let c := alpha v C x
    let e := alpha v C y
    (weight (g 0) (f 0) (h 0) + weight (h 0) (g 0) (f 0) + weight (f 0) (h 0) (g 0)) * D +
      2 * ((g 0+h 0-f 0)*a*b - (f 0+g 0-h 0)*a*c - (f 0+h 0-g 0)*b*e) = 0 := by
  intro D a b c e
  have hD : mixed u A x y - mixed u A y x = D := by
    rw [mixed_eq,mixed_eq,der_symm t.ab.p x y,hx,inner_zero_right,add_zero,add_sub_cancel_left]
  have hf := delta_symm t.ab.len x y
  rw [(t.motion x (y,0)).length (t.shape x),(t.motion y (x,0)).length (t.shape y),
    snd_sub,snd_sub] at hf
  change mixed w B x y - mixed u A x y = mixed w B y x - mixed u A y x at hf
  have hg := delta_symm t.bc.len x y
  rw [(t.motion x (y,0)).rotate.length (t.shape x).rotate,
    (t.motion y (x,0)).rotate.length (t.shape y).rotate,snd_sub,snd_sub] at hg
  change mixed v C x y - mixed w B x y = mixed v C y x - mixed w B y x at hg
  have hB : mixed w B x y - mixed w B y x = D := by linarith
  have hC : mixed v C x y - mixed v C y x = D := by linarith
  have he (p q : Lines d) :=
    form_snd (t.relation p (q,0))
  have hlen (p : Lines d) :
      der f p 0 = alpha w B p - alpha u A p ∧
      der g p 0 = alpha v C p - alpha w B p ∧
      der h p 0 = alpha u A p - alpha v C p :=
    ⟨congrArg fst ((t.motion 0 (p,0)).length (t.shape 0)),
     congrArg fst ((t.motion 0 (p,0)).rotate.length (t.shape 0).rotate),
     congrArg fst ((t.motion 0 (p,0)).rotate.rotate.length (t.shape 0).rotate.rotate)⟩
  have pm (p q : Lines d) (r T : Pt d) : (momentum p (q,0) r T).fst = alpha r T q := rfl
  have qm (p q : Lines d) (r T : Pt d) : (momentum p (q,0) r T).snd = mixed r T p q := rfl
  have sm (p : Lines d) (l : Lines d → ℝ) : (scalar p l).snd = der l p 0 := rfl
  have fm (p : Lines d) (l : Lines d → ℝ) : (scalar p l).fst = l 0 := rfl
  have hax : alpha u A x = 0 := by rw [alpha,hx,inner_zero_right]
  have hby : alpha w B y = 0 := by rw [alpha,hy,inner_zero_right]
  have hx' := he x y
  have hy' := he y x
  simp only [pm,qm,fm,sm,(hlen x).1,(hlen x).2.1,(hlen x).2.2,
    (hlen y).1,(hlen y).2.1,(hlen y).2.2,hax,hby] at hx' hy'
  dsimp only [a,b,c,e]
  linear_combination hx' - hy' - weight (g 0) (f 0) (h 0)*hD -
    weight (h 0) (g 0) (f 0)*hB - weight (f 0) (h 0) (g 0)*hC

end Weyl.Jet.Tri
