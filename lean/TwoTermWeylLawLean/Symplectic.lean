module

public import TwoTermWeylLawLean.Loop

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

namespace Variation

variable {d : ℕ} {Ω : Set (V d)} {x : V d}

/-- The boundary shape operator is the negative Hessian of the
signed distance under the Euclidean identification. -/
theorem shape_symmetric (hΩ : Domain Ω) (hx : x ∈ frontier Ω) (v w : V d) :
    ⟪fderiv ℝ (normal Ω) x v,w⟫ = ⟪fderiv ℝ (normal Ω) x w,v⟫ := by
  have hd := hΩ.2.2.2.2 x hx
  have hd' : ContDiffAt ℝ 1 (fderiv ℝ (sd Ω)) x := hd.fderiv_right (by simp)
  let T : StrongDual ℝ (V d) →L[ℝ] V d :=
    (InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he : fderiv ℝ (normal Ω) x =
      -(T.comp (fderiv ℝ (fderiv ℝ (sd Ω)) x)) :=
    (T.hasFDerivAt.comp x (hd'.differentiableAt one_ne_zero).hasFDerivAt).neg.fderiv
  rw [he]
  change ⟪-((InnerProductSpace.toDual ℝ (V d)).symm
    (fderiv ℝ (fderiv ℝ (sd Ω)) x v)),w⟫ = ⟪-((InnerProductSpace.toDual ℝ (V d)).symm
    (fderiv ℝ (fderiv ℝ (sd Ω)) x w)),v⟫
  rw [inner_neg_left,inner_neg_left,InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply, (hd.isSymmSndFDerivAt (by simp)).eq v w]

def pairing (a b : Phase d) : ℝ := ⟪a.2,b.1⟫ - ⟪b.2,a.1⟫

def drift (v : V d) (s ds : ℝ) (a : Phase d) : Phase d :=
  (a.1 + ds • v + s • a.2,a.2)

def bounce (Ω : Set (V d)) (x : V d) (r dr : ℝ) (a : Phase d) : Phase d :=
  (a.1, a.2 - dr • normal Ω x - r • fderiv ℝ (normal Ω) x a.1)

theorem pairing_drift (v : V d) (s ds dt : ℝ) (a b : Phase d)
    (ha : ⟪a.2,v⟫ = 0) (hb : ⟪b.2,v⟫ = 0) :
    pairing (drift v s ds a) (drift v s dt b) = pairing a b := by
  simp only [pairing,drift,inner_add_right,real_inner_smul_right,ha,hb,real_inner_comm a.2 b.2]
  ring

theorem pairing_bounce (hΩ : Domain Ω) (hx : x ∈ frontier Ω)
    (r dr dr' : ℝ) (a b : Phase d)
    (ha : ⟪normal Ω x,a.1⟫ = 0) (hb : ⟪normal Ω x,b.1⟫ = 0) :
    pairing (bounce Ω x r dr a) (bounce Ω x r dr' b) = pairing a b := by
  simp only [pairing,bounce,inner_sub_left,real_inner_smul_left,ha,hb,
    shape_symmetric hΩ hx a.1 b.1]
  ring

/-- Two variations of the same itinerary. Length and normal-impulse
variations can differ. The underlying lengths and impulses are shared. -/
inductive Chain (Ω : Set (V d)) (a b : Phase d) : Phase d → Phase d → Prop
  | start : Chain Ω a b a b
  | flight {c e : Phase d} (h : Chain Ω a b c e) (v : V d) (s ds dt : ℝ)
      (hc : ⟪c.2,v⟫ = 0) (he : ⟪e.2,v⟫ = 0) :
      Chain Ω a b (drift v s ds c) (drift v s dt e)
  | reflection {c e : Phase d} (h : Chain Ω a b c e) (x : V d) (hx : x ∈ frontier Ω)
      (r dr dr' : ℝ) (hc : ⟪normal Ω x,c.1⟫ = 0) (he : ⟪normal Ω x,e.1⟫ = 0) :
      Chain Ω a b (bounce Ω x r dr c) (bounce Ω x r dr' e)

theorem Chain.preserve {a b c e : Phase d} (h : Chain Ω a b c e) (hΩ : Domain Ω) :
    pairing c e = pairing a b := by
  induction h with
  | start => rfl
  | flight _ v s ds dt hc he ih => exact (pairing_drift v s ds dt _ _ hc he).trans ih
  | reflection _ x hx r dr dr' hc he ih =>
    exact (pairing_bounce hΩ hx r dr dr' _ _ hc he).trans ih

def Endpoint (Ω : Set (V d)) (v : V d) (Du Xu Fv Fx : V d →L[ℝ] V d) : Prop :=
  ∀ w : V d, ⟪w,v⟫ = 0 → ∀ y : V d, Chain Ω (0,w) (y,0) (Fv w,Du w) (y+Fx y,Xu y)

theorem Endpoint.identity {v : V d} {Du Xu Fv Fx : V d →L[ℝ] V d}
    (h : Endpoint Ω v Du Xu Fv Fx) (hΩ : Domain Ω) :
    SymplecticTest v Du Xu Fv Fx := by
  intro w hw y
  have hh := (h w hw y).preserve hΩ
  simp only [pairing,inner_add_right,inner_zero_left,sub_zero] at hh
  rw [inner_sub_left,real_inner_comm (Xu y) (Fv w),real_inner_comm (Du w) (Fx y)]
  linarith

theorem Endpoint.dichotomy {u v : V d} {Du Xu Fv Fx : V d →L[ℝ] V d}
    (h : Endpoint Ω v Du Xu Fv Fx) (hΩ : Domain Ω)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hunit : ∀ w : V d, ⟪w,v⟫ = 0 → ⟪Du w,u⟫ = 0)
    (hv0 : ∀ w : V d, ⟪w,v⟫ = 0 → Fv w = 0) (hx0 : Fx = 0) :
    u = v ∨ (u = -v ∧ ∃ w : V d, ⟪w,v⟫ = 0 ∧ Du w + w ≠ 0) :=
  test_at_critical hΩ.1 hu hv (h.identity hΩ) hunit hv0 hx0

end Variation

end Weyl

