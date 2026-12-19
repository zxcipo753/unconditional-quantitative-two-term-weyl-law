module

public import TwoTermWeylLawLean.TriangleVariation

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Triangle

variable {d : ℕ} {Ω : Set (V d)} {r s : Frame d}

def identityAt (Ω : Set (V d)) (r : Frame d) : Prop :=
  r.total * r.sq ^ 2 * shape Ω r.A (r.side Ω) =
    2 * r.cosine Ω ^ 3 * ⟪r.side Ω,r.side Ω⟫

/-- Degeneracy in all directions forces the curvature in the plane of
the three edges to be twice the cube of the unit normal speed divided
by the perimeter. -/
theorem curvature (hΩ : Domain Ω) (h : Ray Ω r) (hr : Rich Ω r) : identityAt Ω r := by
  let e := r.side Ω
  have hor : ⟪normal Ω r.A,e⟫ = 0 :=
    (tang_identities (normal_self hΩ h.wallA) h.turnA (show e = tang _ _ from rfl)).1
  obtain ⟨s,j,ha,hu,hb,hw⟩ := hr.fix_B h hΩ hor
  have hp := j.fixed_projection h hΩ ha hu hb hw rfl
  have hc := chord_sum h.turnA (h.velocities hΩ).2 (normal_self hΩ h.wallA) h.closes
  change (r.f + r.h - r.g) * r.total * r.sq = 4 * r.f * r.h * r.cosine Ω ^ 2 at hc
  change r.total * r.sq ^ 2 * shape Ω r.A e = 2 * r.cosine Ω ^ 3 * ⟪e,e⟫
  have hf := h.posf
  have hh := h.posh
  have hN := h.posA
  apply mul_left_cancel₀ (show 2 * r.cosine Ω * r.f * r.h ≠ 0 by positivity)
  linear_combination r.total * r.sq * hp + r.cosine Ω ^ 2 * ⟪e,e⟫ * hc

/-- Differentiating the curvature identity with the point A fixed
and the incoming velocity varying in its normal direction is impossible. -/
theorem breaks (hΩ : Domain Ω) (h : Ray Ω r) (hid : identityAt Ω r)
    (j : Jacobi Ω r s) (hv : s.v = normal Ω r.A)
    (hd : (s.total * r.sq ^ 2 + r.total * (2 * r.sq * (2 * r.cosine Ω))) *
        shape Ω r.A (r.side Ω) = 2 * (3 * r.cosine Ω ^ 2) * ⟪r.side Ω,r.side Ω⟫) :
    False := by
  have ht := j.stationary h hΩ
  rw [hv,real_inner_comm] at ht
  change s.total * r.sq + r.total * r.cosine Ω = 0 at ht
  have hsq := (tang_identities (normal_self hΩ h.wallA) h.turnA
    (show r.side Ω = tang _ _ from rfl)).2.2.2.2
  change r.sq = ⟪r.side Ω,r.side Ω⟫ + r.cosine Ω ^ 2 at hsq
  unfold identityAt at hid
  have hn := h.posA
  have hs := h.side_pos hΩ
  have he : 6 * r.cosine Ω ^ 2 * ⟪r.side Ω,r.side Ω⟫ ^ 2 = 0 := by
    linear_combination 3 * r.cosine Ω * hid - r.sq * hd +
      r.sq ^ 2 * shape Ω r.A (r.side Ω) * ht -
      6 * r.cosine Ω ^ 2 * ⟪r.side Ω,r.side Ω⟫ * hsq
  exact (show 0 < 6 * r.cosine Ω ^ 2 * ⟪r.side Ω,r.side Ω⟫ ^ 2 by positivity).ne' he

end Triangle
end Weyl
