module

public import TwoTermWeylLawLean.Upgrade58.DyadicPairs

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped RealInnerProductSpace ENNReal Topology

namespace Weyl.Upgrade58
open Impact

variable {d : ℕ} {Ω : Set (V d)} {G : MvPolynomial (Fin d) ℝ}

variable {D K : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {c : Cut}

theorem mixed_to_pairs {B s p : ℝ} (hs : 0 < s) (hp : 2 < p)
    {A : V d → ℝ} (hA : Integrable A (dx K))
    (ha : ∀ᵐ x ∂dx K, 1 ≤ A x ∧ ∀ L : ℕ, 1 ≤ L → ∀ T : ℝ, s ≤ T →
      (directions d).real (goodDirections Ω (loopExclusion Ω B) L T x)ᶜ ≤ A x * (T/L)^p)
    (hm : MixedPairs Ω S c K B s) : PairBounds S c K := by
  obtain ⟨C,M,t₀,hC,hM,h⟩ := hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp log_cube
  let R := C * M * 2^(p/2) + C * M^2
  have hr : 0 ≤ ratio p := by unfold ratio; positivity
  have hr' : ratio p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  refine ⟨A,ratio p,R,max (exp (exp 1)) (max t₀ N),hA,hr,hr',by unfold R; positivity,
    le_max_left _ _,?_⟩
  filter_upwards [ha,h] with x hx hx'
  refine ⟨hx.1,fun t ht => ?_⟩
  obtain ⟨ht₀,htN⟩ := max_le_iff.mp ((le_max_right _ _).trans ht)
  obtain ⟨hl,ht',hlog⟩ := hN t htN
  have hd : 0 < doubleLog t := by linarith
  obtain ⟨L,J,F,hL,hL',hJ,hF,hrow⟩ := hx' t ht₀
  have hl' : 0 < (L:ℝ) := by exact_mod_cast hL
  refine ⟨J,fun r i => doubleLog t * F r i,C * doubleLog t / √t,?_,?_,?_⟩
  · simp only [← Finset.mul_sum,abs_mul,abs_of_pos hd]
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hF hd.le
  · intro r hJ' i hi
    obtain ⟨T,hT,hT',hbound⟩ := hrow r hJ'
    have ht1 := hs.trans_le hT
    have hmass : rowLoss Ω B L T x ≤ A x * (T/L)^p := by
      unfold rowLoss
      split
      · next hlt =>
        exact one_le_mul_of_one_le_of_one_le hx.1
          (Real.one_le_rpow ((one_le_div hl').mpr hlt.le) (by linarith))
      · exact hx.2 L hL T hT
    have hgain := dyadic_gain hp hx.1 hl' ht1 hT' hmass
    rw [abs_mul,abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left (hbound i hi) hd.le).trans ?_
    calc
      _ = C * (doubleLog t/T * √(rowLoss Ω B L T x)) + C * doubleLog t / √t := by ring
      _ ≤ C * (M * (L/T * √(rowLoss Ω B L T x))) + C * doubleLog t / √t := by
        rw [← mul_assoc M,← mul_div_assoc]
        gcongr
      _ ≤ C * (M * (√(A x) * 2^(p/2) * ratio p ^ r)) + C * doubleLog t / √t := by gcongr
      _ = (C * M * 2^(p/2)) * √(A x) * ratio p ^ r + C * doubleLog t / √t := by ring
      _ ≤ _ := by
        have hle : C * M * 2^(p/2) ≤ R := le_add_of_nonneg_right (by positivity)
        gcongr
  · rw [abs_of_pos (by positivity : 0 < C * doubleLog t / √t)]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ C * M * 2^(p/2)))
    calc
      _ ≤ (M * doubleLog t)^2 * (C * doubleLog t / √t) := by gcongr
      _ = C * M^2 * (doubleLog t ^ 3 / √t) := by ring
      _ ≤ C * M^2 := mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).mpr hlog)

/-- A single exceptional set for all real frequencies and times. The only
spectral input beyond a basis is the mixed sharp comparison. -/
theorem maximal_of_spatial (hΩ : Domain Ω) (hw : ∀ y ∈ frontier Ω, wallValue G y = 0)
    (hv : PathVolume Ω G false) (he : WeakLoss Ω G)
    (hS : BasisFor Ω D σ S) (hk : IsCompact K) (hi : K ⊆ Ω)
    (hm : ∀ B : ℝ, 1 ≤ B → ∃ s : ℝ, 0 < s ∧ MixedPairs Ω S c K B s) :
    MaximalL2 S c K := by
  obtain ⟨B,_,hB,h⟩ := exclusion_loss hΩ hw hv he
  obtain ⟨s,hs,hm'⟩ := hm B hB
  obtain ⟨A,hA,ha⟩ := good_mass hΩ hs (by norm_num : (2:ℝ) < 5/2) (by norm_num) h
  exact maximal_of_pair_bounds hS hk hi (mixed_to_pairs hs (by norm_num : (2:ℝ) < 5/2)
    (hA.mono_measure (Measure.restrict_mono hi le_rfl))
    (ae_restrict_of_ae_restrict_of_subset hi ha) hm')

theorem maximal_exhaustion (ho : IsOpen Ω)
    (h : ∀ K : Set (V d), IsCompact K → K ⊆ Ω → MaximalL2 S c K) :
    ∀ᵐ x ∂dx Ω, maximal S c x ≠ ⊤ ∧ LocalLaw S c x := by
  have : LocallyCompactSpace Ω := ho.locallyCompactSpace
  obtain ⟨K,hK,he⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr (inferInstance : SigmaCompactSpace Ω)
  unfold dx
  rw [← he,ae_restrict_iUnion_iff]
  intro n
  have hi : K n ⊆ Ω := he ▸ subset_iUnion K n
  exact (h _ (hK n) hi).1.mono fun _ hx => ⟨hx,local_of_maximal_finite hx⟩

end Weyl.Upgrade58
