module

public import TwoTermWeylLawLean.WindowBound
public import TwoTermWeylLawLean.AllHits
public import TwoTermWeylLawLean.LoopReduction

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)}

/-- A bounded time window cannot contain arbitrarily many regular
impacts on a positive volume of initial states. -/
theorem bounded_times_null (hΩ : Domain Ω) (T : ℝ) :
    liouville Ω (⋂ n, starts Ω T n) = 0 := by
  let S := fun n => source '' band Ω n (window Ω T)
  have hzero : ambient d (⋂ n, S n) = 0 := by
    by_contra hne
    have hle : (∑' _ : ℕ, ambient d (⋂ n, S n)) ≤ ∑' n, ambient d (S n) :=
      tsum_le_tsum fun n => measure_mono (iInter_subset S n)
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hle
    exact window_mass hΩ T (top_unique hle)
  apply cone_null (MeasurableSet.iInter (starts_measurable hΩ.2.2.1 T)) hzero
  intro z hz r hr hr'
  apply mem_iInter.mpr
  intro n
  obtain ⟨⟨w,b⟩,⟨hp,ht⟩,he⟩ := mem_iInter.mp hz n
  change w = z at he
  subst w
  have hy : b.1.1 ∈ frontier Ω := by
    obtain ⟨a,_,hl⟩ := hp
    exact hl.2.1
  exact ⟨((z,b),r),⟨⟨hp,mem_univ _,hr,hr'⟩,⟨⟨hy,mem_univ _⟩,hp.nonneg,ht.le⟩,
    hr.le,hr'.le⟩,rfl⟩

theorem unbounded_times (hΩ : Domain Ω) :
    ∀ᵐ z ∂liouville Ω, ∀ b : ℕ → Stamp d, (∀ n, Prefix Ω z (n+1) (b n)) →
      Tendsto (fun n => (b n).2) atTop atTop := by
  have he : ∀ᵐ z ∂liouville Ω, ∀ k : ℕ, z ∉ ⋂ n, starts Ω (k : ℝ) n := by
    rw [ae_all_iff]
    intro k
    exact ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using bounded_times_null hΩ k)
  filter_upwards [he] with z hz
  intro b hb
  apply Filter.tendsto_atTop.2
  intro t
  obtain ⟨k,hk⟩ := exists_nat_gt t
  obtain ⟨n,hn⟩ := not_forall.mp (mt mem_iInter.mpr (hz k))
  filter_upwards [eventually_ge_atTop n] with m hm
  by_contra! ht
  exact hn (starts_nested Ω k hm ⟨(z,b m),⟨hb m,ht.trans hk⟩,rfl⟩)

theorem ordinary_null (hΩ : Domain Ω) : liouville Ω (singular Ω) = 0 := by
  have hr : ∀ᵐ z ∂liouville Ω, z.1 ∈ Ω → ∃ p, Ray Ω z p := by
    filter_upwards [finite_hits hΩ,unbounded_times hΩ] with z hs he
    exact fun hz => ray_of_stages hΩ.2.2.1 (hs hz) he
  have he : ∀ᵐ z ∂liouville Ω, z ∉ singular Ω := by
    filter_upwards [hr,(reverse_preserving Ω).quasiMeasurePreserving.ae hr] with z hp hq
    rintro ⟨hz,hn⟩
    obtain ⟨p,hp⟩ := hp hz
    obtain ⟨q,hq⟩ := hq hz
    exact hn ⟨join z p q,complete hz hp hq⟩
  simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp he

end Impact

/-- First clause of Theorem A, with the full agreement quantifiers.
This conclusion is independent of the periodic orbit problem. -/
theorem complete_agreement {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) :
    ∃ E : Set (State d), E ⊆ Ω ×ˢ univ ∧ liouville Ω E = 0 ∧
      ∀ z : State d, z.1 ∈ Ω → z ∉ E → ∃ o, Regular Ω z o ∧ Agrees Ω z o := by
  refine ⟨singular Ω,fun _ hz => ⟨hz.1,mem_univ _⟩,Impact.ordinary_null hΩ,?_⟩
  intro z hz he
  have ho : ∃ o, Regular Ω z o := by
    by_contra hn
    exact he ⟨hz,hn⟩
  obtain ⟨o,h⟩ := ho
  exact ⟨o,h,h.agrees hΩ⟩

theorem theoremA_iff_regular : TheoremA ↔
    ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → liouville Ω {z | RegularReturn Ω z} = 0 := by
  rw [theoremA_iff]
  exact ⟨fun h d Ω hΩ => (h d Ω hΩ).2,fun h d Ω hΩ => ⟨Impact.ordinary_null hΩ,h d Ω hΩ⟩⟩

theorem theoremE_iff_A_local : TheoremE ↔
    TheoremA ∧ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → LocalE Ω := by
  constructor
  · intro h
    have hh := theoremE_iff.mp h
    exact ⟨fun d Ω hΩ => ⟨complete_agreement hΩ,periodic_null_of_loops (hh d Ω hΩ).1⟩,
      fun d Ω hΩ => (hh d Ω hΩ).2⟩
  · exact fun h => (theoremE_iff_local_of_A h.1).mpr h.2

end Weyl
