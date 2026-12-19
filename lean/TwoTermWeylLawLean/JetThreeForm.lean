module

public import TwoTermWeylLawLean.JetThreeContact

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Weyl.Jet.Tri

open Variation TrivSqZeroExt

variable {d k : ℕ}

abbrev Pt (d : ℕ) := Lines d → V d
abbrev Dir2 (d : ℕ) := Lines d × Lines d

/-- Two transverse vertex coordinates, with first variations included. -/
theorem lift_pair {A B : Pt d} {m n : Z d} (hm : m.1 ≠ 0) (hn : n.1 ≠ 0) (x : Lines d)
    (hj : Joint (fderiv ℝ A 0) (fderiv ℝ B 0))
    (hw : ∀ Y, dot m (changeD x A Y) = 0) (ht : ∀ Y, dot n (changeD x B Y) = 0)
    {a b : Z d} (h1 : dot m a = 0) (h2 : dot n b = 0) :
    ∃ Y, changeD x A Y = a ∧ changeD x B Y = b := by
  have h := @onto_pair d _ _ _ _ hj hm hn (fun y => congrArg fst (hw (y,0)))
    (fun y => congrArg fst (ht (y,0)))
  obtain ⟨y,hy,hy'⟩ := h (a := a.1) (b := b.1) (congrArg fst h1) (congrArg fst h2)
  have h3 := congrArg snd (hw (y,0))
  have h4 := congrArg snd (ht (y,0))
  rw [derivative_eq A] at h3
  rw [derivative_eq B] at h4
  have h5 := congrArg snd h1
  have h6 := congrArg snd h2
  simp only [dot,snd_mk,val,snd_zero,show der A y 0 = a.1 from hy,
    show der B y 0 = b.1 from hy'] at h3 h4 h5 h6
  obtain ⟨z,hz,hz'⟩ := h (a := a.2 - der (der A y) x 0) (b := b.2 - der (der B y) x 0)
    (by rw [inner_sub_right]; linarith) (by rw [inner_sub_right]; linarith)
  refine ⟨(y,z),Prod.ext hy ?_,Prod.ext hy' ?_⟩
  · change der (der A y) x 0 + fderiv ℝ A 0 z = _
    rw [hz,add_sub_cancel]
  · change der (der B y) x 0 + fderiv ℝ B 0 z = _
    rw [hz',add_sub_cancel]

structure Edge (A B u : Pt d) (f : Lines d → ℝ) : Prop where
  p : ContDiff ℝ ∞ A
  q : ContDiff ℝ ∞ B
  vel : ContDiff ℝ ∞ u
  len : ContDiff ℝ ∞ f
  unit : same 2 (fun t => ⟪u t,u t⟫) (fun _ => 1)
  eqn : same 2 (fun t => B t - A t) (fun t => f t • u t)
  pos : 0 < f 0

structure Mark (A v u : Pt d) : Prop where
  nz : v 0 - u 0 ≠ 0
  eqn : ∀ i, same 2 (fun t => ⟪v t - u t,der A (axis i) t⟫) (fun _ => 0)

variable {A B C u w v : Pt d} {f g h : Lines d → ℝ}

structure Triple (A B C u w v : Pt d) (f g h : Lines d → ℝ) : Prop where
  ab : Edge A B u f
  bc : Edge B C w g
  ca : Edge C A v h
  ma : Mark A v u
  mb : Mark B u w
  mc : Mark C w v
  joint : Joint (fderiv ℝ A 0) (fderiv ℝ B 0)

theorem Edge.base (e : Edge A B u f) (x : Lines d) :
    val x B - val x A = mul (scalar x f) (val x u) := by
  rw [← val_sub x e.q e.p,← val_mul x e.len e.vel]
  exact val_same x (e.eqn.lower (by decide))

theorem Edge.motion (e : Edge A B u f) (x : Lines d) (Y : Dir2 d) :
    changeD x B Y - changeD x A Y = mul (scalar x f) (changeD x u Y) +
      mul (delta x f Y) (val x u) := by
  rw [← change_sub x Y e.q e.p,← change_mul x Y e.len e.vel]
  exact change_same (e.q.sub e.p) (e.len.smul e.vel) e.eqn x Y

theorem Mark.contact (m : Mark A v u) (ha : ContDiff ℝ ∞ A) (hv : ContDiff ℝ ∞ v)
    (hu : ContDiff ℝ ∞ u) (x : Lines d) (Y Z' : Dir2 d) :
    dot (val x v - val x u) (changeD x A Y) = 0 ∧
    dot (changeD x v Y - changeD x u Y) (changeD x A Z') =
      dot (changeD x v Z' - changeD x u Z') (changeD x A Y) := by
  rw [← val_sub x hv hu,← change_sub x Y hv hu,← change_sub x Z' hv hu]
  exact Tri.contact ha (hv.sub hu) m.eqn x Y Z'

theorem Mark.wall (m : Mark A v u) (ha : ContDiff ℝ ∞ A) (hv : ContDiff ℝ ∞ v)
    (hu : ContDiff ℝ ∞ u) (x : Lines d) (Y : Dir2 d) :
    dot (val x v) (changeD x A Y) = dot (val x u) (changeD x A Y) := by
  exact sub_eq_zero.mp ((dot_sub _ _ _).symm.trans (m.contact ha hv hu x Y Y).1)

theorem Triple.shape (t : Triple A B C u w v f g h) (x : Lines d) :
    Shape (scalar x f) (scalar x g) (scalar x h) (val x u) (val x w) (val x v) := by
  refine ⟨(unit_eq t.ab.vel t.ab.unit x 0).1,(unit_eq t.bc.vel t.bc.unit x 0).1,
    (unit_eq t.ca.vel t.ca.unit x 0).1,?_,?_⟩
  · rw [← t.ab.base x,← t.bc.base x,← t.ca.base x]
    abel
  · rw [isUnit_iff_isUnit_fst,fst_add,fst_add,isUnit_iff_ne_zero]
    exact (add_pos (add_pos t.ab.pos t.bc.pos) t.ca.pos).ne'

theorem Triple.motion (t : Triple A B C u w v f g h) (x : Lines d) (Y : Dir2 d) :
    Motion (scalar x f) (scalar x g) (scalar x h) (val x u) (val x w) (val x v)
      (changeD x A Y) (changeD x B Y) (changeD x C Y) (changeD x u Y) (changeD x w Y)
      (changeD x v Y) (delta x f Y) (delta x g Y) (delta x h Y) :=
  ⟨t.ma.wall t.ab.p t.ca.vel t.ab.vel x Y,t.mb.wall t.bc.p t.ab.vel t.bc.vel x Y,
    t.mc.wall t.ca.p t.bc.vel t.ca.vel x Y,(unit_eq t.ab.vel t.ab.unit x Y).2,
    (unit_eq t.bc.vel t.bc.unit x Y).2,(unit_eq t.ca.vel t.ca.unit x Y).2,
    t.ab.motion x Y,t.bc.motion x Y,t.ca.motion x Y⟩

theorem Triple.lift (t : Triple A B C u w v f g h) (x : Lines d)
    {a b : Z d} (h1 : dot (val x v - val x u) a = 0)
    (h2 : dot (val x u - val x w) b = 0) :
    ∃ Y, changeD x A Y = a ∧ changeD x B Y = b :=
  lift_pair (m := val x v - val x u) (n := val x u - val x w) t.ma.nz t.mb.nz x t.joint
    (fun Y => (t.ma.contact t.ab.p t.ca.vel t.ab.vel x Y Y).1)
    (fun Y => (t.mb.contact t.bc.p t.ab.vel t.bc.vel x Y Y).1) h1 h2

theorem tangent {a b : Z d} (ha : dot a a = 1) (hb : dot b b = 1) :
    dot (a-b) (a+b) = 0 := by
  rw [dot_sub,dot_add',dot_add',ha,hb,dot_comm b a]
  ring

def momentum (x : Lines d) (Y : Dir2 d) (u A : Pt d) :=
  dot (val x u) (changeD x A Y)

theorem Triple.relation (t : Triple A B C u w v f g h) (x : Lines d) (Y : Dir2 d) :
    form (scalar x f) (scalar x g) (scalar x h)
      (momentum x Y u A) (momentum x Y w B) (momentum x Y v C) = 0 := by
  have s := t.shape x
  obtain ⟨Z₁,ha,_⟩ := t.lift x (tangent s.unitV s.unitU) (dot_zero _)
  obtain ⟨Z₂,_,hb⟩ := t.lift x (dot_zero _) (tangent s.unitU s.unitW)
  obtain ⟨X,hX,hX'⟩ := t.lift x
    (t.ma.contact t.ab.p t.ca.vel t.ab.vel x Y Y).1 (dot_zero _)
  have h1 := (t.mb.contact t.bc.p t.ab.vel t.bc.vel x X Z₂).2
  rw [hX',dot_zero,hb] at h1
  have h2 : changeD x A (Y-X) = 0 := by rw [change_sub_dir x _ _ t.ab.p,hX,sub_self]
  have h3 := (t.ma.contact t.ab.p t.ca.vel t.ab.vel x (Y-X) Z₁).2
  rw [h2,dot_zero,ha] at h3
  have he := (t.motion x X).fixed s hX' h1
  have he' := (t.motion x (Y-X)).rotate.rotate.fixed s.rotate.rotate h2 h3
  rw [change_sub_dir x Y X t.ab.p,change_sub_dir x Y X t.bc.p,change_sub_dir x Y X t.ca.p,
    dot_sub',dot_sub',dot_sub'] at he'
  unfold momentum
  unfold form at *
  linear_combination he + he'

end Weyl.Jet.Tri
