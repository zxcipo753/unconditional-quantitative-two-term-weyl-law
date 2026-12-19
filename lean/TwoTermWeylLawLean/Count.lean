module

public import TwoTermWeylLawLean.Flux

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {T : ℝ} {ν : Measure (State d)}

/-- The positive part of minus the normal velocity gives exactly the
outgoing flux density, zero on the opposite hemisphere. -/
def outgoing (Ω : Set (V d)) : Measure (State d) :=
  ((area Ω).prod (directions d)).withDensity
    (fun a => ENNReal.ofReal (-⟪a.2.val, normal Ω a.1⟫))

def K (Ω : Set (V d)) (T : ℝ) (z : State d) : ℝ≥0∞ :=
  ∑' n : ℕ, (starts Ω T n).indicator (fun _ => (1 : ℝ≥0∞)) z

theorem K_measurable (ho : IsOpen Ω) (T : ℝ) : Measurable (K Ω T) :=
  Measurable.tsum (fun n => measurable_const.indicator (starts_measurable ho T n))

theorem mean_count (ho : IsOpen Ω) (hf : FluxIdentities Ω ν) (T : ℝ) :
    (∫⁻ z, K Ω T z ∂liouville Ω) ≤ ENNReal.ofReal T * ν univ := by
  have he : (⋃ n, ends Ω T n) ⊆ univ ×ˢ Ioo 0 T := by
    intro b hb
    obtain ⟨_,⟨z,a⟩,⟨hp,ht⟩,rfl⟩ := mem_iUnion.mp hb
    exact ⟨mem_univ _,hp.positive,ht⟩
  unfold K
  rw [lintegral_tsum (fun n =>
    (measurable_const.indicator (starts_measurable ho T n)).aemeasurable)]
  refine le_trans (b := ∑' n, (ν.prod volume) (ends Ω T n)) (le_of_eq ?_) ?_
  · apply tsum_congr
    intro n
    rw [lintegral_indicator (starts_measurable ho T n),lintegral_one, Measure.restrict_apply_univ,
      volume_stamp ho hf T n]
  rw [← measure_iUnion (ends_disjoint ho T) (ends_measurable ho T)]
  refine (measure_mono he).trans ?_
  rw [Measure.prod_prod,Real.volume_Ioo,sub_zero,mul_comm]

theorem tail_count (ho : IsOpen Ω) (hf : FluxIdentities Ω ν) (T : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    liouville Ω {z | (n : ℝ≥0∞) ≤ K Ω T z} ≤ ENNReal.ofReal T * ν univ / n := by
  have hnp : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact (meas_ge_le_lintegral_div (K_measurable ho T).aemeasurable hnp
    (ENNReal.natCast_ne_top _)).trans (ENNReal.div_le_div_right (mean_count ho hf T) _)

/-- The impact-count lemma with the geometric normalization stated
explicitly, so the hemisphere Jacobian remains a separate obligation. -/
theorem impact_count (ho : IsOpen Ω) (hf : FluxIdentities Ω (outgoing Ω))
    (hμ : outgoing Ω univ = ENNReal.ofReal (omega (d-1) * surf Ω)) (hT : 0 < T) :
    (∫⁻ z, K Ω T z ∂liouville Ω) ≤ ENNReal.ofReal (T * omega (d-1) * surf Ω) ∧
    ∀ n : ℕ, 1 ≤ n → liouville Ω {z | (n : ℝ≥0∞) ≤ K Ω T z} ≤
      ENNReal.ofReal (T * omega (d-1) * surf Ω) / n := by
  rw [mul_assoc,ENNReal.ofReal_mul hT.le,← hμ]
  exact ⟨mean_count ho hf T,fun _ hn => tail_count ho hf T hn⟩

theorem K_top {z : State d} (h : ∀ n, z ∈ starts Ω T n) : K Ω T z = ⊤ := by
  unfold K
  refine Eq.trans ?_ (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero)
  exact tsum_congr fun n => indicator_of_mem (h n) _

/-- No uniform lower bound on the length of a leg is assumed. -/
theorem no_accumulation (ho : IsOpen Ω) (hf : FluxIdentities Ω ν) (hν : ν univ ≠ ⊤) :
    ∀ᵐ z ∂liouville Ω, ∀ T : ℝ, ∃ n : ℕ, z ∉ starts Ω T n := by
  have he : ∀ᵐ z ∂liouville Ω, ∀ k : ℕ, K Ω (k : ℝ) z < ⊤ := by
    rw [ae_all_iff]
    intro k
    apply ae_lt_top (K_measurable ho _)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν)
      (mean_count ho hf _)
  filter_upwards [he] with z hz
  intro t
  obtain ⟨k,hk⟩ := exists_nat_gt t
  by_contra! hh
  apply (hz k).ne
  apply K_top
  intro n
  obtain ⟨p,⟨hp,ht⟩,heq⟩ := hh n
  exact ⟨p,⟨hp,ht.trans hk⟩,heq⟩

/-- Any infinite sequence of finite transverse prefixes has divergent
elapsed times outside one null set, independently of all choices. -/
theorem escape (ho : IsOpen Ω) (hf : FluxIdentities Ω ν) (hν : ν univ ≠ ⊤) :
    ∀ᵐ z ∂liouville Ω, ∀ b : ℕ → Stamp d, (∀ n, Prefix Ω z (n+1) (b n)) →
      Tendsto (fun n => (b n).2) atTop atTop := by
  filter_upwards [no_accumulation ho hf hν] with z hz
  intro b hb
  apply Filter.tendsto_atTop.2
  intro t
  obtain ⟨n,hn⟩ := hz t
  filter_upwards [eventually_ge_atTop n] with m hm
  by_contra! ht
  exact hn (starts_nested Ω t hm ⟨(z,b m),⟨hb m,ht⟩,rfl⟩)

end Impact

end Weyl

