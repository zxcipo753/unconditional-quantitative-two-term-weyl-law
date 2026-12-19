module
public import TwoTermWeylLawLean.WindowBlocks

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d} {T U : Operator Ω}

def LocalBlocks (Ω : Set (V d)) (R : Spectrum d) : Prop :=
  ∀ q : ℚ, Blocks (dx Ω) Ω (fun n x => fluctuation R x n .closed q) (a d*(d*(q:ℝ)))

theorem mono_cut {f : Cut → ℝ → ℝ} (h : CutOrdered f) (c : Cut) :
    MonotoneOn (f c) (Ioi 0) := by
  intro x hx y _ he
  rcases he.eq_or_lt with rfl|hlt
  · exact le_rfl
  exact h c c x y hx hlt

theorem LocalBlocks.full (h : LocalBlocks Ω R) (hΩ : Domain Ω)
    (ho : ∀ x, CutOrdered (fun c t => diagonal R c t x)) :
    ∀ᵐ x ∂dx Ω, ∀ c, LocalLaw R c x := by
  have hs : ∀ᵐ x ∂dx Ω, x ∈ Ω := ae_restrict_mem hΩ.2.2.1.measurableSet
  filter_upwards [ae_all_iff.mpr (fun q => (h q).limit hs)] with x hx
  have he : Samples d (fun t => diagonal R .closed t x) (a d) 0 := by
    intro q
    rw [add_zero]
    exact hx q
  have hl := he.full (by have := hΩ.1; omega) (mono_cut (ho x) .closed)
  simp only [twoTerms,zero_mul,sub_zero] at hl
  exact (ho x).transfer (P:=fun t => a d*t^d) (Q:=fun t => t^(d-1))
    (c:=.closed) (by fun_prop) (by fun_prop) hl

theorem localBlocks_iff (hΩ : Domain Ω) (hR : BasisFor Ω D σ R) :
    LocalBlocks Ω R ↔ ∀ᵐ x ∂dx Ω, LocalLaw R .closed x := by
  refine ⟨fun h => (h.full hΩ (ordered_diagonal hR)).mono fun _ hx => hx .closed,?_⟩
  intro h q
  have := Dirichlet.finite_dx hΩ.2.2.2.1
  apply blocks_of_limit
  · intro n p
    apply IsOpen.measurableSet
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨hx,hx'⟩
    have hc (r : ℝ) : ContinuousOn (diagonal R .closed r) Ω := by
      simp_rw [show diagonal R .closed r = fun y =>
        ∑ j ∈ (finite_below hR .closed r).toFinset, ‖(R.φ j).f y‖^2 from
          funext fun y => diagonal_finite .closed r y (finite_below hR .closed _)]
      exact continuousOn_finsetSum _ fun j _ => (hR.1 j).2.1.continuousOn.norm.pow _
    have ho := hΩ.2.2.1.mem_nhds hx
    have he : ContinuousAt (fun y => |fluctuation R y n .closed q - a d*(d*(q:ℝ))|) x :=
      (((((hc _).continuousAt ho).sub continuousAt_const).div_const _).sub continuousAt_const).abs
    filter_upwards [ho,he.eventually (lt_mem_nhds hx')] with y hy hy'
    exact ⟨hy,hy'⟩
  · filter_upwards [h] with x hx
    have he : twoTerms d (fun t => diagonal R .closed t x) (a d) 0 := by
      simpa only [twoTerms,LocalLaw,zero_mul,sub_zero] using hx
    have hh := samples (by have := hΩ.1; omega) he q
    rw [add_zero] at hh
    exact hh

def InteriorBlocks (Ω : Set (V d)) : Prop :=
  ∀ D, Partition Ω D → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
    ∃ R, BasisFor Ω D σ R ∧ LocalBlocks Ω R

theorem interior_iff (hΩ : Domain Ω) : InteriorBlocks Ω ↔ InteriorLocal Ω := by
  refine forall_congr' fun D => forall_congr' fun _ => forall_congr' fun σ =>
    forall_congr' fun _ => exists_congr fun R => and_congr_right fun hR => ?_
  exact localBlocks_iff hΩ hR

end Weyl.Windows
