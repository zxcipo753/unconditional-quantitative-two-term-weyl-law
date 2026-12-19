module

public import TwoTermWeylLawLean.Upgrade58.WeakCover

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped RealInnerProductSpace ENNReal Topology

namespace Weyl.Upgrade58
open Impact

variable {d : ℕ} {Ω : Set (V d)} {G : MvPolynomial (Fin d) ℝ}

open Asymptotics

/-- A uniform finite order of vanishing is only required at singular points
of the chosen polynomial lying on the physical wall. -/
theorem weakLoss_of_order (hΩ : Domain Ω) {p : ℕ} (hp : 0 < p)
    (hs : ∀ x ∈ frontier Ω, gradient (wallValue G) x = 0 →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝[frontier Ω] x,
        dist y x ^ p ≤ C * ‖gradient (wallValue G) y‖) : WeakLoss Ω G := by
  classical
  let k := 2*p+1
  let P := fun U : Set (V d) => ∃ F : Finset (V d), ∀ᶠ L : ℕ in atTop,
    ∀ y ∈ U, ‖gradient (wallValue G) y‖ ≤ ((L:ℝ)^k)⁻¹ → ∃ x ∈ F, dist y x ≤ 1/((L:ℝ)^2)
  have hc : IsCompact (frontier Ω) :=
    hΩ.2.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hh : P (frontier Ω) := by
    refine hc.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨∅,Eventually.of_forall fun _ y hy => (notMem_empty y hy).elim⟩
    · rintro U V huv ⟨F,hF⟩
      exact ⟨F,hF.mono fun _ h y hy => h y (huv hy)⟩
    · rintro U V ⟨F,hF⟩ ⟨H,hH⟩
      refine ⟨F ∪ H,?_⟩
      filter_upwards [hF,hH] with L hf hh
      rintro y (hy|hy) hl
      · obtain ⟨x,hx,hd⟩ := hf y hy hl
        exact ⟨x,Finset.mem_union_left _ hx,hd⟩
      · obtain ⟨x,hx,hd⟩ := hh y hy hl
        exact ⟨x,Finset.mem_union_right _ hx,hd⟩
    intro x hx
    by_cases h : gradient (wallValue G) x = 0
    · obtain ⟨C,hC,hy⟩ := hs x hx h
      refine ⟨_,hy,{x},?_⟩
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)]
        with L hL
      intro y hy' hj
      have hl : 0 < (L:ℝ) := hC.trans_le hL
      refine ⟨x,Finset.mem_singleton_self _,le_of_pow_le_pow_left₀ hp.ne' (by positivity) ?_⟩
      change dist y x ^ p ≤ C * ‖gradient (wallValue G) y‖ at hy'
      refine hy'.trans ((mul_le_mul hL hj (norm_nonneg _) hl.le).trans_eq ?_)
      rw [show k = 2*p+1 by rfl,pow_succ,pow_mul,div_pow,one_pow]
      field_simp
    · let a := ‖gradient (wallValue G) x‖ / 2
      have ha : 0 < a := half_pos (norm_pos_iff.mpr h)
      have hv := (wall_gradient_continuous G).norm.continuousAt
        (x := x) |>.continuousWithinAt (s := frontier Ω) |>.tendsto
      have hy := hv.eventually (lt_mem_nhds (show a < ‖gradient (wallValue G) x‖ from
        half_lt_self (norm_pos_iff.mpr h)))
      refine ⟨_,hy,∅,?_⟩
      have ht : Tendsto (fun L : ℕ => ((L:ℝ)^k)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by unfold k; omega : k ≠ 0)).comp
          tendsto_natCast_atTop_atTop)
      filter_upwards [ht.eventually (gt_mem_nhds ha)] with L hL
      intro y hy' hj
      exact (hL.not_ge (le_trans (le_of_lt hy') hj)).elim
  obtain ⟨F,hF⟩ := hh
  refine weakLoss_of_cover hΩ (k := k) (C := F.card) (by positivity) ?_
  filter_upwards [hF,eventually_ge_atTop 1] with L h hL
  exact ⟨F,le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hL))),h⟩

/-- In particular the zero set of the defining gradient may meet the
wall at critical points with invertible Hessian. -/
theorem weakLoss_of_hessian (hΩ : Domain Ω)
    (hs : ∀ x ∈ frontier Ω, gradient (wallValue G) x = 0 →
      ∃ A : V d ≃L[ℝ] V d, HasFDerivAt (gradient (wallValue G)) (A : V d →L[ℝ] V d) x) :
    WeakLoss Ω G := by
  refine weakLoss_of_order hΩ (p := 1) one_pos ?_
  intro x hx hg
  obtain ⟨A,hA⟩ := hs x hx hg
  obtain ⟨C,hC,h⟩ := (hA.isTheta_sub A.toHomeomorph.isInducing).symm.isBigO.exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [h.bound.filter_mono (nhdsWithin_le_nhds (s := frontier Ω))] with y hy
  simpa only [pow_one,dist_eq_norm,hg,sub_zero] using hy

end Weyl.Upgrade58
