module

public import TwoTermWeylLawLean.BorelGraph
public import TwoTermWeylLawLean.Observation

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

namespace BorelFlight

variable {d : ℕ} {Ω : Set (V d)}

def test (d L q : ℕ) (ε r : ℝ) : Set (Data d) :=
  {p | ∃ s : ℝ, (s ≤ L ∧ (read p).t q ≤ s ∧ gap (read p) p.1 q s ≤ ε) ∧
    (0 < s ∧ s < (read p).t (q+1) ∧ r * (1+s) < 1)}

theorem gap_cont (q : ℕ) :
    Continuous (fun p : Data d × ℝ => gap (read p.1) p.1.1 q p.2) := by
  unfold gap
  exact ((line_cont q).sub (by fun_prop)).norm.add
    ((((vel_cont q).comp continuous_fst).sub (by fun_prop)).norm)

theorem test_measurable (d L q : ℕ) (ε r : ℝ) : MeasurableSet (test d L q ε r) := by
  let S := {p : Data d × ℝ | p.2 ≤ L ∧ (read p.1).t q ≤ p.2 ∧ gap (read p.1) p.1.1 q p.2 ≤ ε}
  let U := {p : Data d × ℝ | 0 < p.2 ∧ p.2 < (read p.1).t (q+1) ∧ r * (1+p.2) < 1}
  have hS : IsClosed S := (isClosed_le continuous_snd continuous_const).inter
    ((isClosed_le ((time_cont q).comp continuous_fst) continuous_snd).inter
      (isClosed_le (gap_cont q) continuous_const))
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd ((time_cont (q+1)).comp continuous_fst)).inter
      (isOpen_lt (continuous_const.mul (continuous_const.add continuous_snd)) continuous_const))
  exact project_mixed hS hU

theorem W_above {r : ℝ} (hr : 0 ≤ r) (L : ℕ) (ε : ℝ) (z : State d) :
    r < W Ω L ε z ↔
      ∃ o, Regular Ω z o ∧ (z,o.t,o.y,o.u) ∈ ⋃ q ∈ Finset.Icc 1 L, test d L q ε r := by
  rw [W,lt_csSup_iff ⟨1,weight_bdd Ω L ε z⟩ ⟨0,Or.inl rfl⟩]
  constructor
  · rintro ⟨b,(rfl | ⟨s,hs,rfl⟩),hb⟩
    · exact (not_lt_of_ge hr hb).elim
    · obtain ⟨h₁,h₂,o,ho,j,hj,hjL,ha,hb',hc⟩ := hs
      refine ⟨o,ho,mem_biUnion (Finset.mem_Icc.mpr ⟨hj,hjL⟩) ?_⟩
      exact ⟨s,⟨h₂,ha,hc⟩,h₁,hb',(lt_div_iff₀ (by linarith : 0 < 1+s)).mp hb⟩
  · rintro ⟨o,ho,h⟩
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp h
    obtain ⟨s,⟨hsL,ha,hg⟩,hs,hb,hlt⟩ := hj'
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
    exact ⟨1/(1+s),Or.inr ⟨s,⟨hs,hsL,o,ho,j,h₁,h₂,ha,hb,hg⟩,rfl⟩,
      (lt_div_iff₀ (by linarith : 0 < 1+s)).mpr hlt⟩

theorem section_measurable (hΩ : IsOpen Ω) (L q : ℕ) (ε : ℝ) :
    MeasurableSet (nearSection Ω L ε q) := by
  convert project_regular hΩ (test_measurable d L q ε 0) using 1
  ext z
  constructor
  · rintro ⟨o,ho,s,hs,hL,⟨ha,hb⟩,hg⟩
    exact ⟨o,ho,s,⟨hL,ha,hg⟩,hs,hb,by simp⟩
  · rintro ⟨o,ho,s,⟨hL,ha,hg⟩,hs,hb,_⟩
    exact ⟨o,ho,s,hs,hL,⟨ha,hb⟩,hg⟩

end BorelFlight

/-- First (measurability) conclusion of Theorem C. No regular-return
theorem or almost-everywhere completeness assumption is used. -/
theorem measurable_W {d : ℕ} {Ω : Set (V d)} (hΩ : IsOpen Ω) (L : ℕ) (ε : ℝ) :
    Measurable (W Ω L ε) := by
  apply measurable_of_Ioi
  intro r
  rcases lt_or_ge r 0 with hr | hr
  · have he : W Ω L ε ⁻¹' Ioi r = univ :=
      eq_univ_of_forall fun _ => hr.trans_le W_nonneg
    rw [he]
    exact MeasurableSet.univ
  · have ht : MeasurableSet (⋃ q ∈ Finset.Icc 1 L, BorelFlight.test d L q ε r) :=
      MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
        BorelFlight.test_measurable _ _ _ _ _
    convert BorelFlight.project_regular hΩ ht using 1
    ext z
    exact BorelFlight.W_above hr L ε z

theorem measurable_regularReturn {d : ℕ} {Ω : Set (V d)} (hΩ : IsOpen Ω) :
    MeasurableSet {z | RegularReturn Ω z} := by
  have id : {z | RegularReturn Ω z} =
      ⋃ L : ℕ, ⋃ q ∈ Finset.Icc 1 L, nearSection Ω L 0 q := by
    ext z
    constructor
    · rintro ⟨o,ho,j,hj,s,hs,hx,hv⟩
      have hp : 0 < s := ho.2.2.1.trans_le
        ((ho.mono.monotone (by exact_mod_cast hj : (1 : ℤ) ≤ j)).trans hs.1)
      obtain ⟨n,hn⟩ := exists_nat_gt s
      refine mem_iUnion.mpr ⟨max n j,mem_biUnion
        (Finset.mem_Icc.mpr ⟨hj,le_max_right _ _⟩) ?_⟩
      exact ⟨o,ho,s,hp,hn.le.trans (by exact_mod_cast (le_max_left n j)),hs,by simp [gap,hx,hv]⟩
    · intro hz
      obtain ⟨L,hL⟩ := mem_iUnion.mp hz
      obtain ⟨q,hq,o,ho,s,_,_,hs,hg⟩ := mem_iUnion₂.mp hL
      unfold gap at hg
      exact ⟨o,ho,q,(Finset.mem_Icc.mp hq).1,s,hs,
        sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
          (by linarith [norm_nonneg (o.u q - z.2.val)]) (norm_nonneg _))),
        sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
          (by linarith [norm_nonneg (o.atFlight q s - z.1)]) (norm_nonneg _)))⟩
  rw [id]
  exact MeasurableSet.iUnion fun L => MeasurableSet.iUnion fun q => MeasurableSet.iUnion
    fun _ => BorelFlight.section_measurable hΩ L q 0

theorem dynamic_iff_restricted : TheoremC ↔
    ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      ∀ (w : Wall) (β : ℝ), 0 < β → β < 1 / 2 → Spectral Ω (w.D Ω) 0 fun S =>
        ∀ c, Restricted Ω β (err Ω w S c) := by
  refine ⟨?_,dynamic_from_restricted (fun _ _ hΩ L ε _ => measurable_W hΩ.2.2.1 L ε)⟩
  intro h d Ω hΩ w β hβ hb
  obtain ⟨hs,hr⟩ := (h d Ω hΩ).2 w β hβ hb
  refine ⟨hs,fun S hS c => ?_⟩
  obtain ⟨K,hK,hR⟩ := dynamic_each (hr S hS c)
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  let A := K * (1 + (liouville Ω).real univ)
  have hA : K ≤ A := le_mul_of_one_le_right hK.le (by
    simpa only [le_add_iff_nonneg_right] using (measureReal_nonneg (μ := liouville Ω)
      (s := univ)))
  refine ⟨A,1,2,hK.trans_le hA,one_pos,?_⟩
  filter_upwards [hR,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)] with t ht hl
  constructor
  · apply (ht 2 ⟨le_rfl, by simpa using hl⟩).trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    have hi : (∫ z, W Ω 2 (t ^ (-β)) z ∂liouville Ω) ≤
        ∫ _ : State d, (1 : ℝ) ∂liouville Ω :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => W_nonneg)
        (integrable_const _) (Eventually.of_forall fun _ => W_le_one)
    rw [integral_const, smul_eq_mul,mul_one] at hi
    exact add_le_add (by norm_num) hi
  · intro j hj hj'
    rw [one_mul] at hj'
    exact (ht j ⟨hj,hj'⟩).trans (mul_le_mul_of_nonneg_right hA (dynamic_nonneg _ _ _ _))

end Weyl

