module

public import TwoTermWeylLawLean.Upgrade58.PathGeometry

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal Topology

namespace Weyl.Upgrade58
open Impact Charge Collar

variable {d L q k : ℕ} {Ω : Set (V d)} {G : MvPolynomial (Fin d) ℝ}
  {z : State d} {o : Orbit d} {s c H β : ℝ}

def weakHits (Ω : Set (V d)) (G : MvPolynomial (Fin d) ℝ) (L : ℕ) (δ : ℝ) :=
  {z | ∃ o, Regular Ω z o ∧ ∃ i : ℕ, o.t (i+1) ≤ L ∧
    ‖gradient (wallValue G) (o.y (i+1))‖ ≤ δ}

theorem wall_gradient_continuous (G : MvPolynomial (Fin d) ℝ) :
    Continuous (gradient (wallValue G)) := by
  have hg : Jet.poly G.totalDegree (wallValue G) := ⟨G,le_rfl,fun _ => rfl⟩
  exact (InnerProductSpace.toDual ℝ (V d)).symm.continuous.comp
    (hg.smooth.continuous_fderiv (by simp))

theorem weakHits_vanish (hΩ : Domain Ω)
    (hreg : ∀ y ∈ frontier Ω, gradient (wallValue G) y ≠ 0) :
    ∀ᶠ L : ℕ in atTop, weakHits Ω G L (L:ℝ)⁻¹ = ∅ := by
  have hc : IsCompact (frontier Ω) :=
    hΩ.2.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  rcases (frontier Ω).eq_empty_or_nonempty with hf|hf
  · filter_upwards with L
    apply eq_empty_of_forall_notMem
    rintro z ⟨o,ho,_⟩
    simpa [hf] using ho.hit 0
  obtain ⟨y,hy,hm⟩ := hc.exists_isMinOn hf (wall_gradient_continuous G).norm.continuousOn
  have hp := norm_pos_iff.mpr (hreg y hy)
  filter_upwards [tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.eventually
    (gt_mem_nhds hp)] with L hL
  apply eq_empty_of_forall_notMem
  rintro z ⟨o,ho,i,_,hi⟩
  exact hL.not_ge ((hm (ho.hit (i+1))).trans hi)

/-- The position and flight bounds and cleared incidence estimate follow
outside the two discarded sets. The box exponent is independent of q. -/
theorem path_geometry (hΩ : Domain Ω) (hw : ∀ y ∈ frontier Ω, wallValue G y = 0)
    (k : ℕ) :
    ∀ᶠ L : ℕ in atTop, let H := (L:ℝ)^(k+2)
      ∀ q : ℕ, 1 ≤ q → ∀ z, z ∉ largeCollar Ω L ∪ weakHits Ω G L ((L:ℝ)^k)⁻¹ →
      ∀ o, Regular Ω z o → ∀ s : ℝ, s ≤ L → s ∈ Ico (o.t q) (o.t (q+1)) →
      ‖o.atFlight q s - z.1‖ ≤ (L:ℝ)⁻¹ / 2 →
        (∀ i ≤ q, segmentTime o q s i ∈ Icc H⁻¹ H) ∧
        (∀ i ≤ q+1, ∀ j, |vertex o z q s i j| ≤ H) ∧
        (∀ i : ℕ, i < q → H⁻¹ ≤ |⟪o.u i,gradient (wallValue G) (o.y (i+1))⟫|) := by
  obtain ⟨r,C,M,hb⟩ := uniform hΩ
  obtain ⟨c,hc,_,hsp⟩ := spacing hΩ hb
  obtain ⟨R,hR⟩ := hΩ.2.2.2.1.closure.subset_closedBall 0
  have ht : Tendsto (fun L : ℕ => (L:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,ht.eventually (gt_mem_nhds hc),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with L hL hLc hLR
  let H := (L:ℝ)^(k+2)
  have hl : 2 ≤ (L:ℝ) := by exact_mod_cast hL
  have hl' : 1 ≤ (L:ℝ) := by linarith
  have hp : 0 < (L:ℝ) := by linarith
  have hH : (L:ℝ) ≤ H := le_self_pow₀ hl' (by omega)
  have hei : H⁻¹ ≤ (L:ℝ)⁻¹ * (L:ℝ)⁻¹ := by
    rw [← mul_inv,← sq]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hl' (by omega : 2 ≤ k+2))
  have ha : H⁻¹ ≤ (L:ℝ)⁻¹ / 2 := by
    rw [div_eq_mul_inv]
    exact hei.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num : (0:ℝ) < 2) hl) (by positivity))
  have hj : H⁻¹ ≤ (L:ℝ)⁻¹ * ((L:ℝ)^k)⁻¹ := by
    rw [← mul_inv,mul_comm (L:ℝ),← pow_succ]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hl' (by omega : k+1 ≤ k+2))
  dsimp only
  intro q hq z hz o ho s hs hi he
  have hz' : z ∉ largeCollar Ω L := fun h => hz (Or.inl h)
  refine ⟨segment_bounds hΩ hc (hsp z o ho) hz' ho hq hi.1 hs he hH ha
    (hei.trans (mul_le_mul_of_nonneg_right hLc.le (by positivity))),?_,
    incidence_gradient hΩ hw hz' ho (hi.1.trans hs) (by positivity) ?_ hj⟩
  · intro i _
    apply vertex_bounds ho hi
    intro x hx
    exact (show ‖x‖ ≤ R by simpa using hR hx).trans (hLR.trans hH)
  · intro i h
    apply le_of_not_gt
    intro hn
    exact hz (Or.inr ⟨o,ho,i,(ho.mono.monotone (by omega : (i:ℤ)+1 ≤ q)).trans
      (hi.1.trans hs),hn.le⟩)

end Weyl.Upgrade58
