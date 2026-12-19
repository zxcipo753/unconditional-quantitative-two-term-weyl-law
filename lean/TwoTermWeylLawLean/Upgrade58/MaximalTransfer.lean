module

public import TwoTermWeylLawLean.Upgrade58.MaximalReduction
public import TwoTermWeylLawLean.SpectralInvariance

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped RealInnerProductSpace ENNReal Topology

namespace Weyl.Upgrade58
open Impact

variable {d : ℕ} {Ω : Set (V d)} {G : MvPolynomial (Fin d) ℝ}

variable {D K : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

/-- The left-limit argument applies above the lower frequency endpoint.
At the endpoint itself the strict cutoff is bounded separately. -/
theorem maximal_transfer (ho : IsOpen Ω) (hS : BasisFor Ω D σ S) (hR : BasisFor Ω D σ R)
    (hk : IsCompact K) (hi : K ⊆ Ω) (h : MaximalL2 S .closed K) (c : Cut) :
    MaximalL2 R c K := by
  obtain ⟨C,hC,hb⟩ := bounded_part hR hk hi c (le_refl (exp (exp 1)))
  let M := fun x => C + (maximal S .closed x).toReal
  have hp (x) : 0 ≤ M x := add_nonneg hC ENNReal.toReal_nonneg
  have hle : ∀ᵐ x ∂dx K, maximal R c x ≤ ENNReal.ofReal (M x) := by
    filter_upwards [h.1,ae_restrict_mem hk.measurableSet] with x hx hx'
    apply iSup_le
    rintro ⟨t,ht⟩
    apply ENNReal.ofReal_le_ofReal
    rcases (show exp (exp 1) ≤ t from ht).eq_or_lt with h0|h0
    · exact (hb x hx' t ⟨ht,h0.ge⟩).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    refine le_trans ?_ (le_add_of_nonneg_left hC)
    rw [diagonal_change ho hR hS c t (hi hx')]
    cases c
    · exact maximal_controls hx ht
    have ht' : 0 < t := (exp_pos _).trans h0
    have hl : 0 < Real.log t := Real.log_pos ((Real.one_lt_exp_iff.mpr (exp_pos _)).trans h0)
    let f := fun s : ℝ => doubleLog s / s^(d-1) * |diagonal S .strict t x - a d * s^d|
    have hf : ContinuousAt f t := by
      unfold f doubleLog
      fun_prop (disch := positivity)
    apply le_of_tendsto (hf.continuousWithinAt (s := Iio t))
    filter_upwards [diagonal_left hS ht',(lt_mem_nhds h0).filter_mono nhdsWithin_le_nhds]
      with s hs hs'
    simpa only [hs,f] using maximal_controls hx hs'.le
  have : IsFiniteMeasure (dx K) := by
    constructor
    rw [dx,Measure.restrict_apply_univ]
    exact hk.measure_lt_top
  have hm : MemLp M 2 (dx K) := (memLp_const C).add h.2
  refine ⟨hle.mono fun _ he => ne_of_lt (he.trans_lt ENNReal.ofReal_lt_top),
    hm.of_le (maximal_measurable hR hk.measurableSet hi c).ennreal_toReal.aestronglyMeasurable ?_⟩
  filter_upwards [hle] with x hx
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,Real.norm_of_nonneg (hp x)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq (ENNReal.toReal_ofReal (hp x))

theorem maximal_all (hΩ : Domain Ω) (hw : ∀ y ∈ frontier Ω, wallValue G y = 0)
    (hv : PathVolume Ω G false) (he : WeakLoss Ω G)
    (hS : BasisFor Ω D σ S)
    (hm : ∀ K : Set (V d), IsCompact K → K ⊆ Ω → ∀ B : ℝ, 1 ≤ B →
      ∃ s : ℝ, 0 < s ∧ MixedPairs Ω S .closed K B s) :
    Spectral Ω D σ fun R => ∀ c,
      (∀ K : Set (V d), IsCompact K → K ⊆ Ω → MaximalL2 R c K) ∧
      ∀ᵐ x ∂dx Ω, maximal R c x ≠ ⊤ ∧ LocalLaw R c x := by
  refine ⟨⟨S,hS⟩,fun R hR c => ?_⟩
  have h (K : Set (V d)) (hk : IsCompact K) (hi : K ⊆ Ω) : MaximalL2 R c K :=
    maximal_transfer hΩ.2.2.1 hS hR hk hi
      (maximal_of_spatial hΩ hw hv he hS hk hi (hm K hk hi)) c
  exact ⟨h,maximal_exhaustion hΩ.2.2.1 h⟩

end Weyl.Upgrade58
