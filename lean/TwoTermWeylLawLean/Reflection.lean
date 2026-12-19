module

public import TwoTermWeylLawLean.Flights

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d : ℕ} {Ω : Set (V d)} {z : State d} {o : Orbit d} {N u : V d}

theorem normal_continuous (hΩ : Domain Ω) {x : V d} (hx : x ∈ frontier Ω) :
    ContinuousAt (normal Ω) x := by
  have hd := (hΩ.2.2.2.2 x hx).continuousAt_fderiv (by simp)
  exact (((InnerProductSpace.toDual ℝ (V d)).symm.continuous.continuousAt).comp hd).neg

theorem sd_boundary {x : V d} (h : x ∈ frontier Ω) : sd Ω x = 0 := by
  rw [frontier_eq_closure_inter_closure] at h
  rw [sd, infDist_zero_of_mem_closure h.2, infDist_zero_of_mem_closure h.1, sub_zero]

theorem inner_reflect (N u : V d) :
    ⟪reflect N u, reflect N u⟫ =
      ⟪u,u⟫ + 4 * ⟪u,N⟫ ^ 2 * (⟪N,N⟫ - 1) := by
  simp only [reflect,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right, real_inner_comm N u]
  ring

theorem normal_unit_of_reflection (hu : ‖u‖ = 1) (hv : ‖reflect N u‖ = 1)
    (ha : 0 < ⟪u,N⟫) : ⟪N,N⟫ = 1 := by
  have he := inner_reflect N u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq u,hu,hv] at he
  have hz : 4 * ⟪u,N⟫ ^ 2 * (⟪N,N⟫ - 1) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))

theorem tang_orthogonal (hn : ⟪N,N⟫ = 1) (u : V d) : ⟪tang N u,N⟫ = 0 := by
  simp only [tang, inner_sub_left, real_inner_smul_left, hn, mul_one, sub_self]

theorem tang_reflect (hn : ⟪N,N⟫ = 1) (u : V d) :
    tang N (reflect N u) = tang N u := by
  simp only [tang, reflect, inner_sub_left, real_inner_smul_left, hn, mul_one]
  module

theorem tang_norm (hu : ‖u‖ = 1) (hn : ⟪N,N⟫ = 1) :
    ‖tang N u‖ ^ 2 = 1 - ⟪u,N⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [tang, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right,real_inner_comm N u,hn,real_inner_self_eq_norm_sq u,hu]
  ring

theorem hyperbolic_split (hu : ‖u‖ = 1) (hn : ⟪N,N⟫ = 1) (ha : 0 < ⟪u,N⟫) :
    ‖tang N u‖ < 1 ∧
      tang N u + Real.sqrt (1 - ‖tang N u‖ ^ 2) • N = u ∧
      tang N u - Real.sqrt (1 - ‖tang N u‖ ^ 2) • N = reflect N u := by
  have he := tang_norm hu hn
  refine ⟨by nlinarith [sq_pos_of_pos ha], ?_⟩
  rw [he, sub_sub_cancel, Real.sqrt_sq ha.le]
  unfold tang reflect
  constructor <;> module

theorem Regular.incidence (h : Regular Ω z o) (i : ℤ) :
    0 < ⟪o.u (i-1),normal Ω (o.y i)⟫ :=
  (h.2.2.2.2.2.2.2.2 i).2.2.1

theorem Regular.turn (h : Regular Ω z o) (i : ℤ) :
    o.u i = reflect (normal Ω (o.y i)) (o.u (i-1)) :=
  (h.2.2.2.2.2.2.2.2 i).2.2.2.1

theorem Regular.unitNormal (h : Regular Ω z o) (i : ℤ) :
    ⟪normal Ω (o.y i),normal Ω (o.y i)⟫ = 1 :=
  normal_unit_of_reflection (h.speed _) (by rw [← h.turn i, h.speed]) (h.incidence i)

theorem Regular.cover (h : Regular Ω z o) (s : ℝ) :
    ∃ i : ℤ, s ∈ Ico (o.t i) (o.t (i+1)) := by
  obtain ⟨m,hm⟩ := (h.2.2.2.2.2.2.1.eventually (eventually_gt_atTop s)).exists
  obtain ⟨n,hn⟩ := (h.2.2.2.2.2.2.2.1.eventually (eventually_le_atBot s)).exists
  obtain ⟨i,hi,hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => o.t i ≤ s)
    ⟨m,fun j hj => (h.mono.lt_iff_lt.mp (hj.trans_lt hm)).le⟩ ⟨n,hn⟩
  refine ⟨i,hi,lt_of_not_ge fun he => ?_⟩
  exact (not_le_of_gt (by omega : i < i+1)) (hmax _ he)

def Orbit.idx (o : Orbit d) (s : ℝ) : ℤ := sSup {i | o.t i ≤ s}

theorem Regular.idx_eq (h : Regular Ω z o) {s : ℝ} {i : ℤ}
    (hs : s ∈ Ico (o.t i) (o.t (i+1))) : o.idx s = i := by
  have hu : i ∈ upperBounds {j | o.t j ≤ s} := by
    intro j hj
    have hh : j < i+1 := h.mono.lt_iff_lt.mp (lt_of_le_of_lt hj hs.2)
    omega
  exact le_antisymm (csSup_le ⟨i,hs.1⟩ hu) (le_csSup ⟨i,hu⟩ hs.1)

def Orbit.curve (o : Orbit d) (Ω : Set (V d)) (s : ℝ) : Phase d :=
  compress Ω (o.atFlight (o.idx s) s) (o.u (o.idx s))

theorem Regular.curve_open (h : Regular Ω z o) {s : ℝ} {i : ℤ}
    (hs : s ∈ Ioo (o.t i) (o.t (i+1))) :
    o.curve Ω s = (o.atFlight i s, o.u i) := by
  rw [Orbit.curve, h.idx_eq (i := i) ⟨hs.1.le,hs.2⟩, compress]
  simp only [h.openFlight i s hs, ite_true]

theorem Regular.curve_hit (h : Regular Ω z o) (hΩ : IsOpen Ω) (i : ℤ) :
    o.curve Ω (o.t i) = (o.y i, tang (normal Ω (o.y i)) (o.u (i-1))) := by
  rw [Orbit.curve, h.idx_eq (i := i) ⟨le_rfl,h.mono (by omega)⟩]
  simp only [Orbit.atFlight, sub_self, zero_smul, add_zero, compress,
    h.outside hΩ i, ite_false, h.turn i, tang_reflect (h.unitNormal i)]

end Weyl

