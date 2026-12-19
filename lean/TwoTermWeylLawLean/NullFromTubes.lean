module

public import TwoTermWeylLawLean.BorelWeight

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d q L J : ℕ} {Ω : Set (V d)} {M : ℕ → ℕ} {β : ℝ}

/-- A zero-tolerance return at a fixed flight belongs to every larger
observation window, with any nonnegative tolerance. -/
theorem section_inclusion (hL : L ≤ J) {ε : ℝ} (he : 0 ≤ ε) :
    nearSection Ω L 0 q ⊆ nearSection Ω J ε q := by
  rintro z ⟨o,ho,s,hs,hL',hi,hg⟩
  exact ⟨o,ho,s,hs,hL'.trans (by exact_mod_cast hL),hi,hg.trans he⟩

theorem measure_section_le (hΩ : Domain Ω) {ε α : ℝ} {r : ℕ → ℝ}
    (h : TubeBound Ω J ε α r) (hq : q ∈ Icc 1 J) :
    (liouville Ω).real (nearSection Ω J ε q) ≤ α + r q := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨E,hE,hq'⟩ := h
  have hu : nearSection Ω J ε q ⊆ E ∪ (nearSection Ω J ε q \ E) := by
    intro z hz
    by_cases he : z ∈ E
    · exact Or.inl he
    · exact Or.inr ⟨hz,he⟩
  exact (measureReal_mono hu).trans ((measureReal_union_le _ _).trans
    (add_le_add hE (hq' q hq)))

theorem section_null_of_smooth_tubes (hΩ : Domain Ω) (hM : ∀ k, 2 ≤ M k)
    (hβ : 0 < β) (hg : SmoothTubes Ω M β) (hq : q ∈ Icc 1 L)
    (hj : (Jet.failures d q).Nonempty) :
    liouville Ω (nearSection Ω L 0 q) = 0 := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨C,hC,hg⟩ := hg
  let m := (liouville Ω).real (nearSection Ω L 0 q)
  suffices m = 0 from (ENNReal.toReal_eq_zero_iff _).mp this |>.resolve_right (by finiteness)
  by_contra hn
  have hm : 0 < m := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  obtain ⟨J,hJ⟩ := exists_nat_gt ((C+1)/m)
  obtain ⟨t,ht,hp,hr⟩ := (hg.and ((eventually_gt_atTop 0).and
    ((psi_tendsto d M hβ).eventually (eventually_ge_atTop (max 2 (max J L)))))).exists
  let K := psi d M β t
  change max 2 (max J L) ≤ K at hr
  have hK : 2 ≤ K := by omega
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hKp : (0 : ℝ) < K := by linarith
  have ha := saving_qualifies hK
  have hq' : q ∈ Icc 1 K := ⟨hq.1,hq.2.trans (by omega)⟩
  have hb := measure_section_le hΩ (ht K ha.1) hq'
  have hh := term_bound hM (by omega : 1 ≤ K) (Jet.index_positive hj) hp
    ((complexity_le_iff (by omega : 1 ≤ K)).mp ha.2 q hq')
  have hmk : m ≤ (C+1) / (K : ℝ) := by
    apply (measureReal_mono (section_inclusion (Ω := Ω) (q := q) (by omega : L ≤ K)
      (Real.rpow_nonneg hp.le (-β)))).trans
    apply hb.trans
    rw [add_div]
    exact add_le_add le_rfl (hh.trans (one_div_le_one_div_of_le hKp
      (le_self_pow₀ hK' (by decide))))
  have hjk : (J : ℝ) ≤ K := by exact_mod_cast (by omega : J ≤ K)
  exact ((div_lt_iff₀ hm).mp (hJ.trans_le hjk)).not_ge
    (by simpa only [mul_comm] using (le_div_iff₀ hKp).mp hmk)

/-- An alternative to the companion's qualitative nondegeneracy input,
if the stronger quantitative tube theorem has already been established. -/
theorem regular_null_of_smooth_tubes (hΩ : Domain Ω) (hM : ∀ k, 2 ≤ M k)
    (hβ : 0 < β) (hg : SmoothTubes Ω M β)
    (hj : ∀ q, 1 ≤ q → (Jet.failures d q).Nonempty) :
    liouville Ω {z | RegularReturn Ω z} = 0 := by
  have hi : {z | RegularReturn Ω z} ⊆
      ⋃ L : ℕ, ⋃ q ∈ Finset.Icc 1 L, nearSection Ω L 0 q := by
    rintro z ⟨o,ho,j,hj,s,hs,hx,hv⟩
    have hp : 0 < s := ho.2.2.1.trans_le
      ((ho.mono.monotone (by exact_mod_cast hj : (1 : ℤ) ≤ j)).trans hs.1)
    obtain ⟨n,hn⟩ := exists_nat_gt s
    refine mem_iUnion.mpr ⟨max n j,mem_biUnion
      (Finset.mem_Icc.mpr ⟨hj,le_max_right _ _⟩) ?_⟩
    exact ⟨o,ho,s,hp,hn.le.trans (by exact_mod_cast (le_max_left n j)),hs,by simp [gap,hx,hv]⟩
  apply measure_mono_null hi
  apply measure_iUnion_null
  intro L
  apply measure_iUnion_null
  intro q
  apply measure_iUnion_null
  intro hq
  have hq' := Finset.mem_Icc.mp hq
  exact section_null_of_smooth_tubes hΩ hM hβ hg hq' (hj q hq'.1)

end Weyl

