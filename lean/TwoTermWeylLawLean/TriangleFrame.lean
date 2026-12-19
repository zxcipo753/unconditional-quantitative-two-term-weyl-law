module

public import TwoTermWeylLawLean.TriangleLengths

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Triangle

/-- The positions, unnormalised velocities and flight times. The incoming
line has velocity v and meets A after time l. -/
structure Frame (d : ℕ) where
  A : V d
  B : V d
  C : V d
  v : V d
  u : V d
  w : V d
  l : ℝ
  f : ℝ
  g : ℝ
  h : ℝ

variable {d : ℕ} {Ω : Set (V d)} {r s : Frame d}

def Frame.total (r : Frame d) := r.f + r.g + r.h
def Frame.sq (r : Frame d) := ⟪r.v,r.v⟫
def Frame.cosine (r : Frame d) (Ω : Set (V d)) := ⟪r.v,normal Ω r.A⟫
def Frame.side (r : Frame d) (Ω : Set (V d)) := tang (normal Ω r.A) r.v

structure Ray (Ω : Set (V d)) (r : Frame d) : Prop where
  wallA : r.A ∈ frontier Ω
  wallB : r.B ∈ frontier Ω
  wallC : r.C ∈ frontier Ω
  posA : 0 < r.cosine Ω
  posB : 0 < ⟪r.u,normal Ω r.B⟫
  posC : 0 < ⟪r.w,normal Ω r.C⟫
  turnA : r.u = mirror (normal Ω r.A) r.v
  turnB : r.w = mirror (normal Ω r.B) r.u
  turnC : r.v = mirror (normal Ω r.C) r.w
  posf : 0 < r.f
  posg : 0 < r.g
  posh : 0 < r.h
  ab : r.B = r.A + r.f • r.u
  bc : r.C = r.B + r.g • r.w
  ca : r.A = r.C + r.h • r.v

def impulse (Ω : Set (V d)) (A v a : V d) : V d :=
  (2 * ⟪v,fderiv ℝ (normal Ω) A a⟫) • normal Ω A +
    (2 * ⟪v,normal Ω A⟫) • fderiv ℝ (normal Ω) A a

/-- First variation. No derivative of the last reflection is needed. -/
structure Jacobi (Ω : Set (V d)) (r s : Frame d) : Prop where
  wallA : ⟪normal Ω r.A,s.A⟫ = 0
  wallB : ⟪normal Ω r.B,s.B⟫ = 0
  wallC : ⟪normal Ω r.C,s.C⟫ = 0
  turnA : s.u = mirror (normal Ω r.A) s.v - impulse Ω r.A r.v s.A
  turnB : s.w = mirror (normal Ω r.B) s.u - impulse Ω r.B r.u s.B
  ab : s.B = s.A + (r.f • s.u + s.f • r.u)
  bc : s.C = s.B + (r.g • s.w + s.g • r.w)
  ca : s.A = s.C + (r.h • s.v + s.h • r.v)
  speedU : ⟪s.u,r.u⟫ = ⟪s.v,r.v⟫
  speedW : ⟪s.w,r.w⟫ = ⟪s.v,r.v⟫

def Rich (Ω : Set (V d)) (r : Frame d) : Prop :=
  ∀ a b : V d, ⟪normal Ω r.A,a⟫ = 0 →
    ∃ s, Jacobi Ω r s ∧ s.A = a ∧ s.v = b

theorem Ray.closes (h : Ray Ω r) : r.f • r.u + r.g • r.w + r.h • r.v = 0 := by
  have he := h.ca
  rw [h.bc,h.ab] at he
  exact add_left_cancel (a := r.A) (by simpa only [add_assoc,add_zero] using he.symm)

theorem Ray.velocities (h : Ray Ω r) (hΩ : Domain Ω) :
    ⟪r.u,r.u⟫ = r.sq ∧ ⟪r.w,r.w⟫ = r.sq := by
  refine ⟨by rw [h.turnA,mirror_pair (normal_self hΩ h.wallA)]; rfl,?_⟩
  rw [h.turnB,mirror_pair (normal_self hΩ h.wallB),h.turnA,
    mirror_pair (normal_self hΩ h.wallA)]
  rfl

theorem Ray.sq_pos (h : Ray Ω r) : 0 < r.sq := by
  have hv : r.v ≠ 0 := by
    intro hv
    have ha := h.posA
    simp [Frame.cosine,hv] at ha
  exact real_inner_self_pos.mpr hv

theorem turns_differ {x y N : V d} (hy : y = mirror N x)
    (hn : ⟪N,N⟫ = 1) (hp : 0 < ⟪x,N⟫) : x ≠ y := by
  intro he
  have ht := congrArg (fun z => ⟪z,N⟫) (he.trans hy)
  change ⟪x,N⟫ = ⟪reflect N x,N⟫ at ht
  rw [reflect,inner_sub_left,real_inner_smul_left,hn] at ht
  linarith

theorem Ray.side_pos (h : Ray Ω r) (hΩ : Domain Ω) :
    0 < ⟪r.side Ω,r.side Ω⟫ := by
  apply real_inner_self_pos.mpr
  exact not_normal h.turnA (h.velocities hΩ).2 (real_inner_self_pos.mp h.sq_pos)
    h.posg h.closes (turns_differ h.turnB (normal_self hΩ h.wallB) h.posB)
      (turns_differ h.turnC (normal_self hΩ h.wallC) h.posC)

/-- The variation of the ordinary perimeter (speed times total time)
vanishes. This formulation is homogeneous and avoids square roots. -/
theorem Jacobi.stationary (j : Jacobi Ω r s) (h : Ray Ω r) (hΩ : Domain Ω) :
    s.total * r.sq + r.total * ⟪s.v,r.v⟫ = 0 := by
  have ha : ⟪s.A,r.u⟫ = ⟪s.A,r.v⟫ := by
    rw [h.turnA,← mirror_self (normal_self hΩ h.wallA),mirror_fix j.wallA]
  have hb : ⟪s.B,r.w⟫ = ⟪s.B,r.u⟫ := by
    rw [h.turnB,← mirror_self (normal_self hΩ h.wallB),mirror_fix j.wallB]
  have hc : ⟪s.C,r.v⟫ = ⟪s.C,r.w⟫ := by
    rw [h.turnC,← mirror_self (normal_self hΩ h.wallC),mirror_fix j.wallC]
  have h₁ := congrArg (fun x => ⟪x,r.u⟫) j.ab
  have h₂ := congrArg (fun x => ⟪x,r.w⟫) j.bc
  have h₃ := congrArg (fun x => ⟪x,r.v⟫) j.ca
  obtain ⟨hu,hw⟩ := h.velocities hΩ
  simp only [inner_add_left,real_inner_smul_left,hu,hw,j.speedU,j.speedW,ha,hb,hc] at h₁ h₂ h₃
  unfold Frame.total Frame.sq at *
  linear_combination -h₁ - h₂ - h₃

end Triangle
end Weyl
