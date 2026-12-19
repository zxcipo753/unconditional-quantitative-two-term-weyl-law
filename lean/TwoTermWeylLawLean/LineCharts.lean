module

public import TwoTermWeylLawLean.SwitchJac
public import TwoTermWeylLawLean.Missed

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)}

def meets (Ω : Set (V d)) (p : Phase d) (s : ℝ) : Prop :=
  p.1 + s • p.2 ∈ frontier Ω ∧ ⟪p.2,normal Ω (p.1 + s • p.2)⟫ ≠ 0

def switches (Ω : Set (V d)) (p q : Phase d) (s : ℝ) : Prop :=
  meets Ω p s ∧ p.1 + s • p.2 = q.1 + s • q.2 ∧
  q.2 = reflect (normal Ω (p.1 + s • p.2)) p.2

theorem switches.symm {p q : Phase d} {s : ℝ} (h : switches Ω p q s) (hΩ : Domain Ω) :
    switches Ω q p s := by
  obtain ⟨⟨hy,ha⟩,he,hv⟩ := h
  refine ⟨⟨he ▸ hy,?_⟩,he.symm,?_⟩
  · rw [← he,hv,reflect,inner_sub_left,real_inner_smul_left,normal_self hΩ hy]
    simpa only [mul_one,show ∀ x : ℝ, x - 2*x = -x from fun _ => by ring,neg_ne_zero] using ha
  · rw [← he,hv,reflect_involutive (normal_self hΩ hy)]

theorem root_chart {X : Type} [TopologicalSpace X] {S : Set X} {f : X → Phase d} {t : X → ℝ}
    (hΩ : Domain Ω) (hc : Continuous f) (ht : ContinuousOn t S)
    (hm : ∀ y ∈ S, meets Ω (f y) (t y)) {x : X} (hx : x ∈ S) :
    ∃ l : Phase d → ℝ, ∀ᶠ y in 𝓝[S] x,
      l (f y) = t y ∧ DifferentiableAt ℝ l (f y) ∧
      ∀ᶠ p in 𝓝 (f y), sd Ω (point l p) = 0 := by
  obtain ⟨l,hl,hs,he⟩ := Variation.implicit_hit (p := f x) (s := t x) (P := Prod.fst)
    (U := Prod.snd) hΩ contDiffAt_fst contDiffAt_snd (hm x hx).1 (hm x hx).2
  have hz : ∀ᶠ p in 𝓝 (f x), sd Ω (point l p) = 0 := by
    have h₁ : Tendsto (fun p => (p,l p)) (𝓝 (f x)) (𝓝 (f x,t x)) :=
      hs ▸ continuousAt_id.prodMk_nhds hl.continuousAt
    filter_upwards [h₁.eventually he] with p hp
    exact hp.mpr rfl
  have h₂ := hc.continuousWithinAt.prodMk_nhds (ht x hx)
  refine ⟨l,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₂.eventually he,
    hc.continuousWithinAt.eventually ((hl.eventually (by simp)).and hz.eventually_nhds)] with
    y hy he' hd
  exact ⟨he'.mp (sd_boundary (hm y hy).1),hd.1.differentiableAt one_ne_zero,hd.2⟩

theorem line_chart {X : Type} [TopologicalSpace X] {S : Set X} {f g : X → Phase d} {t : X → ℝ}
    (hΩ : Domain Ω) (hc : Continuous f) (ht : ContinuousOn t S)
    (hm : ∀ y ∈ S, switches Ω (f y) (g y) (t y)) {x : X} (hx : x ∈ S) :
    ∃ F : Phase d → Phase d, ∀ᶠ y in 𝓝[S] x,
      F (f y) = g y ∧ DifferentiableAt ℝ F (f y) ∧ |(fderiv ℝ F (f y)).det| = 1 := by
  obtain ⟨l,hl⟩ := root_chart hΩ hc ht (fun y hy => (hm y hy).1) hx
  refine ⟨changeLine Ω l,?_⟩
  filter_upwards [hl,self_mem_nhdsWithin] with y hh hy
  obtain ⟨⟨hw,ha⟩,he,hv⟩ := hm y hy
  have hp : point l (f y) = (f y).1 + t y • (f y).2 := by rw [point,hh.1]
  have hu : spin Ω l (f y) = (g y).2 := by rw [spin,hp,← hv]
  have hw' : point l (f y) ∈ frontier Ω := hp.symm ▸ hw
  refine ⟨?_,(change_differential hΩ hh.2.1 hw').1,
    change_det hΩ hh.2.1 hw' (by rw [hp]; exact ha) hh.2.2⟩
  rw [changeLine,hp,he,hh.1,hu,add_sub_cancel_right,Prod.mk.eta]

def phase (z : State d) (r : ℝ) : Phase d := (z.1,r • z.2.val)

def free (b : Stamp d) (r : ℝ) : Phase d := (line b 0,r • b.1.2.val)

theorem free_at (b : Stamp d) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (free b r).1 + (s/r) • (free b r).2 = line b s := by
  simp only [free,line,smul_smul,div_mul_cancel₀ _ hr.ne']
  module

theorem Leg.switches {a b : Stamp d} (hl : Leg Ω a b) {r : ℝ} (hr : 0 < r) :
    Impact.switches Ω (free a r) (free b r) (b.2/r) := by
  unfold Impact.switches meets
  rw [free_at a hr,free_at b hr,hl.2.2.1]
  refine ⟨⟨hl.2.1,?_⟩,?_,?_⟩
  · change ⟪r • a.1.2.val,normal Ω b.1.1⟫ ≠ 0
    rw [real_inner_smul_left]
    exact (mul_pos hr hl.2.2.2.1).ne'
  · simp [line]
  · simp only [free,hl.2.2.2.2.1,reflect,smul_sub,smul_smul,real_inner_smul_left]
    rw [mul_left_comm]

end Impact
end Weyl
