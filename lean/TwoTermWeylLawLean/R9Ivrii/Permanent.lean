module
public import TwoTermWeylLawLean.R9Ivrii.Reversal

/-! ## Infinite regular itineraries and wandering sets

A summable itinerary ultimately leaves some basic neighborhood of
its initial state. Sampling at a sufficiently large fixed stride makes
this into a no-return condition. No measure is used to prove disjointness. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory TopologicalSpace
open scoped Topology ContDiff
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {z : State d} {V : Set (State d)}

def live (Ω : Set (E d)) := {z | ∀ n : ℕ, (regularMap Ω)^[n] z ∈ regularStep Ω}

theorem Domain.live_measurable (h : Domain ∞ Ω) : MeasurableSet (live Ω) := by
  have he : live Ω = ⋂ n : ℕ, (regularMap Ω)^[n] ⁻¹' regularStep Ω := by
    ext
    simp only [live,mem_ofPred_eq,mem_iInter,mem_preimage]
  rw [he]
  exact MeasurableSet.iInter fun n => h.step_measurable.preimage
    (h.regularMap_measurable.iterate n)

theorem live_step (hz : z ∈ live Ω) : z ∈ regularStep Ω := hz 0

theorem live_iterate (n : ℕ) : MapsTo (regularMap Ω)^[n] (live Ω) (live Ω) := by
  intro y hy i
  rw [← Function.iterate_add_apply]
  exact hy _

theorem Domain.live_inj (h : Domain ∞ Ω) (n : ℕ) :
    InjOn (regularMap Ω)^[n] (live Ω) := by
  have hi : InjOn (regularMap Ω) (live Ω) := by
    intro x hx y hy he
    have hx' := live_step hx
    have hy' := live_step hy
    rw [regularMap_apply hx'.1 hx'.2,regularMap_apply hy'.1 hy'.2] at he
    exact h.step_injective hx' hy' he
  exact hi.iterate (live_iterate 1) n

theorem Accumulates.live_mem (ha : Accumulates Ω z)
    (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω) : z ∈ live Ω := by
  intro i
  rw [ha.iterate h hz]
  exact ⟨(ha.regular hz i).section h,ha.1 i⟩

def avoiding (Ω : Set (E d)) (V : Set (State d)) (N : ℕ) :=
  {z | z ∈ live Ω ∧ z ∈ V ∧ ∀ m : ℕ, 0 < m → (regularMap Ω)^[m * (N+1)] z ∉ V}

theorem Domain.avoiding_measurable (h : Domain ∞ Ω) (hv : MeasurableSet V) (N : ℕ) :
    MeasurableSet (avoiding Ω V N) := by
  have he : avoiding Ω V N = live Ω ∩ (V ∩ ⋂ m : ℕ, ⋂ _ : 0 < m,
      (regularMap Ω)^[m * (N+1)] ⁻¹' Vᶜ) := by
    ext
    simp only [avoiding,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_preimage,mem_compl_iff]
  rw [he]
  exact h.live_measurable.inter <| hv.inter <| MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => hv.compl.preimage (h.regularMap_measurable.iterate _)

theorem Domain.avoiding_disjoint (h : Domain ∞ Ω) (V : Set (State d)) (N : ℕ) :
    Pairwise (fun i j : ℕ => Disjoint ((regularMap Ω)^[i * (N+1)] '' avoiding Ω V N)
      ((regularMap Ω)^[j * (N+1)] '' avoiding Ω V N)) := by
  have hd (i j : ℕ) (hlt : i < j) : Disjoint ((regularMap Ω)^[i * (N+1)] '' avoiding Ω V N)
      ((regularMap Ω)^[j * (N+1)] '' avoiding Ω V N) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hj : j * (N+1) = i * (N+1) + (j-i) * (N+1) := by
      rw [← Nat.add_mul,Nat.add_sub_of_le hlt.le]
    rw [hj,Function.iterate_add_apply] at he
    have he' := h.live_inj _ (live_iterate _ hy.1) hx.1 he
    exact hy.2.2 (j-i) (Nat.sub_pos_of_lt hlt) (he'.symm ▸ hx.2.1)
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (hd i j) fun hji => (hd j i hji).symm

theorem accumulating_avoiding (h : Domain ∞ Ω) :
    accumulatingSection Ω ⊆ ⋃ V : countableBasis (State d), ⋃ N : ℕ, avoiding Ω V N := by
  rintro z ⟨hz,ha⟩
  have hn := ha.nonrecurrent h hz
  simp only [not_forall,exists_prop,not_frequently] at hn
  obtain ⟨s,hs,he⟩ := hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  obtain ⟨V,hV,hzV,hVs⟩ := (isBasis_countableBasis _).mem_nhds_iff.mp hs
  refine mem_iUnion.mpr ⟨⟨V,hV⟩,mem_iUnion.mpr ⟨N,ha.live_mem h hz,hzV,?_⟩⟩
  intro m hm hy
  exact hN _ ((Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ hm)) (hVs hy)

end Ivrii
