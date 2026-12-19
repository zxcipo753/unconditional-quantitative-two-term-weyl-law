module

public import TwoTermWeylLawLean.Upgrade58.AlgebraicWalls
public import TwoTermWeylLawLean.BallDomain

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Real
open scoped Topology ENNReal

namespace Weyl.Upgrade58

variable {d : ℕ} {Ω D K : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

/-- Use the extended nonnegative reals so infinite pointwise suprema are retained. -/
def maximal (S : Spectrum d) (c : Cut) (x : V d) : ℝ≥0∞ :=
  ⨆ t : Ici (exp (exp 1)), ENNReal.ofReal
    (doubleLog t / (t.val ^ (d-1)) * |diagonal S c t x - a d * t.val ^ d|)

def MaximalL2 (S : Spectrum d) (c : Cut) (K : Set (V d)) : Prop :=
  (∀ᵐ x ∂dx K, maximal S c x ≠ ⊤) ∧ MemLp (fun x => (maximal S c x).toReal) 2 (dx K)

theorem continuous_diagonal (hs : BasisFor Ω D σ S) (c : Cut) (t : ℝ) :
    ContinuousOn (diagonal S c t) Ω := by
  simp_rw [show diagonal S c t = fun x =>
      ∑ j ∈ (finite_below hs c t).toFinset, ‖(S.φ j).f x‖ ^ 2 from
    funext fun x => diagonal_finite c t x (finite_below hs c t)]
  exact continuousOn_finsetSum _ fun j _ => (hs.1 j).2.1.continuousOn.norm.pow _

/-- No countability restriction on frequencies is needed for measurability.
At fixed frequency the kernel is continuous in the spatial variable. -/
theorem maximal_measurable (hs : BasisFor Ω D σ S) (hk : MeasurableSet K)
    (hi : K ⊆ Ω) (c : Cut) : AEMeasurable (maximal S c) (dx K) := by
  apply aemeasurable_restrict_of_measurable_subtype hk
  apply LowerSemicontinuous.measurable
  unfold maximal
  apply lowerSemicontinuous_iSup
  intro t
  apply Continuous.lowerSemicontinuous
  have h := continuousOn_iff_continuous_domRestrict.mp ((continuous_diagonal hs c t).mono hi)
  exact ENNReal.continuous_ofReal.comp (continuous_const.mul ((h.sub continuous_const).abs))

theorem maximal_controls {x : V d} {c : Cut} (hx : maximal S c x ≠ ⊤)
    {t : ℝ} (ht : exp (exp 1) ≤ t) :
    doubleLog t / t ^ (d-1) * |diagonal S c t x - a d * t ^ d| ≤ (maximal S c x).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hx).mp
    (le_iSup (fun s : Ici (exp (exp 1)) => ENNReal.ofReal
      (doubleLog s / s.val ^ (d-1) * |diagonal S c s x - a d * s.val ^ d|)) ⟨t,ht⟩)

theorem local_of_maximal_finite {x : V d} {c : Cut} (hx : maximal S c x ≠ ⊤) :
    LocalLaw S c x := by
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (exp (exp 1)),
    doubleLog_tendsto.eventually (eventually_ge_atTop ((maximal S c x).toReal / ε))]
    with t ht he
  have hp : 0 < t := (exp_pos _).trans_le ht
  have hh := (maximal_controls hx ht).trans ((div_le_iff₀ hε).mp he)
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hp _), mul_assoc] at hh
  have hl : 0 < doubleLog t := by
    have : 1 < Real.log t := (Real.one_lt_exp_iff.mpr one_pos).trans_le
      ((Real.le_log_iff_exp_le hp).mpr ht)
    exact Real.log_pos this
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pow_pos hp _)]
  exact le_of_mul_le_mul_left hh hl

/-- In any basis of the Dirichlet ball, the maximal function is infinite at
the center for each endpoint convention. -/
theorem ball_center_infinite {T : Spectrum 3} (hs : BasisFor Ball.U (frontier Ball.U) 0 T)
    (c : Cut) : maximal T c 0 = ⊤ := by
  by_contra hf
  exact Ball.failure hs c (local_of_maximal_finite hf)

theorem MaximalL2.local {c : Cut} (h : MaximalL2 S c K) :
    ∀ᵐ x ∂dx K, LocalLaw S c x := h.1.mono fun _ hx => local_of_maximal_finite hx

/-- The sum over the shorter available time uses the reverse dyadic
index r. There are r+1 pairs in its triangular row. -/
def pairConstant (ρ : ℝ) := ∑' r : ℕ, ((r : ℝ) + 1) * ρ ^ r

theorem pair_sum {ρ b e : ℝ} (hr : 0 ≤ ρ) (hr' : ρ < 1) (hb : 0 ≤ b)
    (J : ℕ) (F : ℕ → ℕ → ℝ)
    (hf : ∀ r ≤ J, ∀ i ≤ r, |F r i| ≤ b * ρ ^ r + e) :
    |∑ r ∈ Finset.range (J+1), ∑ i ∈ Finset.range (r+1), F r i| ≤
      b * pairConstant ρ + (J + 1 : ℝ)^2 * |e| := by
  have hn : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr]
  have hs : Summable (fun r : ℕ => ((r : ℝ) + 1) * ρ ^ r) := by
    simpa [add_mul] using (summable_pow_mul_geometric_of_norm_lt_one 1 hn).add
      (summable_geometric_of_norm_lt_one hn)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r ∈ Finset.range (J+1), (b * (((r : ℝ)+1)*ρ^r) + (J+1 : ℝ) * |e|) := by
      refine Finset.sum_le_sum fun r h => ?_
      have hJ := Nat.le_of_lt_succ (Finset.mem_range.mp h)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply (Finset.sum_le_sum (fun i hi => hf r hJ i
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).trans
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_add,
        mul_left_comm _ b]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (le_abs_self e) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg e)))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one, sq, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum _ fun i _ => by positivity) hb) le_rfl

/-- Bounded frequencies contribute a constant on each interior compact set. -/
theorem bounded_part (hs : BasisFor Ω D σ S) (hk : IsCompact K) (hi : K ⊆ Ω)
    (c : Cut) {T : ℝ} (ht : exp (exp 1) ≤ T) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, ∀ t ∈ Icc (exp (exp 1)) T,
      doubleLog t / t ^ (d-1) * |diagonal S c t x - a d * t ^ d| ≤ A := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn ((continuous_diagonal hs c (T+1)).mono hi)
  have ht1 : 1 ≤ exp (exp 1) := Real.one_le_exp (Real.exp_pos _).le
  have hT : 0 < T := lt_of_lt_of_le (exp_pos _) ht
  refine ⟨T * (|B| + |a d| * T ^ d),by positivity,fun x hx t htt => ?_⟩
  have h1 : 1 ≤ t := ht1.trans htt.1
  have htp : 0 < t := by linarith
  have hu : t < T+1 := by linarith [htt.2]
  have hn : 0 ≤ diagonal S c t x := by
    rw [diagonal_finite c t x (finite_below hs c t)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdiag : |diagonal S c t x| ≤ |B| := by
    rw [abs_of_nonneg hn]
    exact (ordered_diagonal hs x c c t (T+1) htp hu).trans
      ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB x hx : |diagonal S c (T+1) x| ≤ B).trans
        (le_abs_self B)))
  have hw : doubleLog t / t ^ (d-1) ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    exact ((Real.log_le_self (Real.log_nonneg h1)).trans
      ((Real.log_le_self htp.le).trans htt.2)).trans
      (le_mul_of_one_le_right hT.le (one_le_pow₀ h1))
  refine mul_le_mul hw ((abs_sub _ _).trans (add_le_add hdiag ?_)) (abs_nonneg _) hT.le
  rw [abs_mul,abs_of_nonneg (pow_nonneg htp.le _)]
  gcongr
  exact htt.2

/-- An estimate for triangular rows, indexed from the longest time.
The error e includes the uniform smoothing remainder for one pair.
All frequencies use a single exceptional null set. -/
def PairBounds (S : Spectrum d) (c : Cut) (K : Set (V d)) : Prop :=
  ∃ (A : V d → ℝ) (ρ C T : ℝ), Integrable A (dx K) ∧
    0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ C ∧ exp (exp 1) ≤ T ∧
    ∀ᵐ x ∂dx K, 1 ≤ A x ∧ ∀ t ≥ T, ∃ (J : ℕ) (F : ℕ → ℕ → ℝ) (e : ℝ),
      doubleLog t / t ^ (d-1) * |diagonal S c t x - a d * t ^ d| ≤
        |∑ r ∈ Finset.range (J+1), ∑ i ∈ Finset.range (r+1), F r i| ∧
      (∀ r ≤ J, ∀ i ≤ r, |F r i| ≤ C * √(A x) * ρ ^ r + e) ∧
      (J+1 : ℝ)^2 * |e| ≤ C

theorem maximal_of_pair_bounds (hs : BasisFor Ω D σ S) (hk : IsCompact K) (hi : K ⊆ Ω)
    {c : Cut} (hb : PairBounds S c K) : MaximalL2 S c K := by
  obtain ⟨A,ρ,C,T,hA,hr,hr',hc,ht,he⟩ := hb
  obtain ⟨B,hB,hb'⟩ := bounded_part hs hk hi c ht
  let M := fun x => B + C + C * |pairConstant ρ| * √(A x)
  have hp (x) : 0 ≤ M x := by unfold M; positivity
  have hu : ∀ᵐ x ∂dx K, maximal S c x ≤ ENNReal.ofReal (M x) := by
    filter_upwards [he,ae_restrict_mem hk.measurableSet] with x hx hxK
    apply iSup_le
    rintro ⟨t,ht'⟩
    apply ENNReal.ofReal_le_ofReal
    by_cases h : T ≤ t
    · obtain ⟨J,F,e,hF,hi',he'⟩ := hx.2 t h
      have hs' := pair_sum hr hr' (show 0 ≤ C * √(A x) by positivity) J F hi'
      apply hF.trans
      apply hs'.trans
      unfold M
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (pairConstant ρ))
        (show 0 ≤ C * √(A x) by positivity)]
    · exact (hb' x hxK t ⟨ht',le_of_not_ge h⟩).trans
        ((le_add_of_nonneg_right hc).trans (le_add_of_nonneg_right (by positivity)))
  have hf : ∀ᵐ x ∂dx K, maximal S c x ≠ ⊤ :=
    hu.mono fun _ h => ne_of_lt (h.trans_lt ENNReal.ofReal_lt_top)
  have ha : MemLp (fun x => √(A x)) 2 (dx K) := by
    rw [memLp_two_iff_integrable_sq hA.aemeasurable.sqrt.aestronglyMeasurable]
    apply hA.congr
    filter_upwards [he] with x hx
    exact (Real.sq_sqrt (zero_le_one.trans hx.1)).symm
  let : IsFiniteMeasure (dx K) := by
    constructor
    rw [dx,Measure.restrict_apply_univ]
    exact hk.measure_lt_top
  have hm : MemLp M 2 (dx K) :=
    (memLp_const (B+C)).add (ha.const_mul (C * |pairConstant ρ|))
  refine ⟨hf,hm.of_le (maximal_measurable hs hk.measurableSet hi c).ennreal_toReal.aestronglyMeasurable ?_⟩
  filter_upwards [hu] with x hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hp x),abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq (ENNReal.toReal_ofReal (hp x))

end Weyl.Upgrade58
