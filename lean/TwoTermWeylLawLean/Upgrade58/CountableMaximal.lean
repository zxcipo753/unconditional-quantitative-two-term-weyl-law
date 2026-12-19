module
public import TwoTermWeylLawLean.Upgrade58.RationalRows
public import TwoTermWeylLawLean.Upgrade58.IntegerBoxes
public import TwoTermWeylLawLean.Upgrade58.MaximalTransfer
public import TwoTermWeylLawLean.RightProjector
@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Upgrade58
open Real Impact
variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}
variable {G : MvPolynomial (Fin d) ℝ} {o : Bool}

variable {K : Set (V d)} {B s : ℝ}

def RationalRows (Ω : Set (V d)) (S : Spectrum d) (K : Set (V d)) (B s : ℝ) : Prop :=
  ∃ C M t₀ : ℝ, 0 < C ∧ 0 < M ∧ ∀ᵐ x ∂dx K, ∀ t : ℚ, t₀ ≤ (t:ℝ) →
    RowBound Ω S .closed B s C M x t

theorem diagonal_right (hS : BasisFor Ω D σ S) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ u in 𝓝[>] t, diagonal S .closed u = diagonal S .closed t := by
  filter_upwards [below_right hS ht] with u hu
  funext x
  rw [diagonal_finite _ _ _ (finite_below hS .closed u),
    diagonal_finite _ _ _ (finite_below hS .closed t)]
  congr 1
  ext i
  simp only [Set.Finite.mem_toFinset,hu]

theorem mixed_iff_rational (hS : BasisFor Ω D σ S) (hs : 0 < s) :
    MixedPairs Ω S .closed K B s ↔ RationalRows Ω S K B s := by
  rw [mixed_iff_rows hs]
  constructor
  · rintro ⟨C,M,N,hC,hM,h⟩
    exact ⟨C,M,N,hC,hM,h.mono fun x hx t ht => hx t ht⟩
  rintro ⟨C,M,N,hC,hM,h⟩
  refine ⟨2*C,2*M,max N (exp (exp 1)),by positivity,by positivity,?_⟩
  filter_upwards [h] with x hx
  intro t ht
  obtain ⟨hn,h₁⟩ := max_le_iff.mp ht
  have ht' : 1 < t :=
    (one_lt_exp_iff.mpr (exp_pos 1)).trans_le h₁
  have hp : 0 < t := zero_lt_one.trans ht'
  have hl : 0 < log t := log_pos ht'
  have hd : 0 < doubleLog t := log_pos ((one_lt_exp_iff.mpr zero_lt_one).trans_le
    (by simpa only [log_exp] using log_le_log (exp_pos _) h₁))
  let f := fun u : ℝ => |diagonal S .closed t x - Weyl.a d * u^d| / u^(d-1)
  have hf : ContinuousAt f t := by unfold f; fun_prop (disch := positivity)
  have hg : ContinuousAt doubleLog t := by unfold doubleLog; fun_prop (disch := positivity)
  have hc : ∀ᶠ u in 𝓝[>] t, diagonal S .closed u = diagonal S .closed t ∧
      f t - C / √t < f u ∧ doubleLog u < 2*doubleLog t := by
    have hf₀ : ∀ᶠ u in 𝓝 t, f t - C / √t < f u :=
      hf.eventually (lt_mem_nhds (sub_lt_self _ (by positivity)))
    have hg₀ : ∀ᶠ u in 𝓝 t, doubleLog u < 2*doubleLog t :=
      hg.eventually (gt_mem_nhds (by linarith : doubleLog t < 2*doubleLog t))
    exact (diagonal_right hS hp).and ((hf₀.and hg₀).filter_mono nhdsWithin_le_nhds)
  obtain ⟨v,hv,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (show t < v from hv)
  obtain ⟨he,hf',hg'⟩ := hsub (show (u:ℝ) ∈ Ioo t v from ⟨hu,hu'⟩)
  obtain ⟨L,J,T,hL,hL',hJ,hT,hb⟩ := hx u (hn.trans hu.le)
  refine ⟨L,J,T,hL,?_,?_,hT,?_⟩
  · have hh : doubleLog t ≤ doubleLog u := log_le_log hl (log_le_log hp hu.le)
    exact (hh.trans hL').trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · linarith [mul_le_mul_of_nonneg_left hg'.le hM.le]
  rw [he] at hb
  let b := fun r : ℕ => ((r:ℝ)+1)*(C*rowCost Ω B L (T r) x t)
  have hsum : f u ≤ ∑ r ∈ Finset.range (J+1), b r := by
    refine hb.trans (Finset.sum_le_sum fun r _ => ?_)
    unfold b rowCost
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (sqrt_le_sqrt hu.le)))
      hC.le) (by positivity)
  have hlow : C / √t ≤ ∑ r ∈ Finset.range (J+1), b r := by
    refine le_trans ?_ (Finset.single_le_sum (f := b) ?_ (Finset.mem_range.mpr
      (show 0 < J+1 by omega)))
    · have ht₀ := hs.trans_le (hT 0 (Nat.zero_le _)).1
      simp only [b,Nat.cast_zero,zero_add,one_mul,rowCost,mul_add,mul_one_div]
      exact le_add_of_nonneg_left (by positivity)
    · intro r hr
      have := hs.trans_le (hT r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).1
      unfold b rowCost
      positivity
  change f t ≤ _
  refine le_trans (b := 2*∑ r ∈ Finset.range (J+1), b r) (by linarith) ?_
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun r _ => by unfold b; ring)

theorem maximal_of_countable (hΩ : Domain Ω) (hw : ∀ y ∈ frontier Ω, wallValue G y = 0)
    (hv : IntegerBoxes Ω G false) (he : WeakLoss Ω G)
    (hS : BasisFor Ω D σ S)
    (hm : ∀ K : Set (V d), IsCompact K → K ⊆ Ω → ∀ B : ℝ, 1 ≤ B →
      ∃ s : ℝ, 0 < s ∧ RationalRows Ω S K B s) :
    Spectral Ω D σ fun R => ∀ c,
      (∀ K : Set (V d), IsCompact K → K ⊆ Ω → MaximalL2 R c K) ∧
      ∀ᵐ x ∂dx Ω, maximal R c x ≠ ⊤ ∧ LocalLaw R c x := by
  refine maximal_all hΩ hw (hv.volume hΩ) he hS ?_
  intro K hk hk' B hb
  obtain ⟨s,hs,h⟩ := hm K hk hk' B hb
  exact ⟨s,hs,(mixed_iff_rational hS hs).mpr h⟩

end Weyl.Upgrade58
