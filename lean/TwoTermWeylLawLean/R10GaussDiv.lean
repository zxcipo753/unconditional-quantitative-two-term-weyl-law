module

public import TwoTermWeylLawLean.R10GraphArea
public import TwoTermWeylLawLean.R10DynUnitary
public import TwoTermWeylLawLean.TraceChart
public import TwoTermWeylLawLean.PolarVolume

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal NNReal ComplexConjugate

namespace Weyl
namespace GaussDiv

open MeasureId Dyn

variable {n d : ℕ}

/-! ## Helper lemmas for coordinate splitting, indicator measurability, and smooth bumps -/

private theorem continuous_projV (i : Fin (n + 1)) : Continuous (projV i) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) (i.succAbove j))

private theorem contDiff_insertV_affine (i : Fin (n + 1)) (c : ℝ) :
    ContDiff ℝ ∞ (fun u : V n => insertV i u c) := by
  let L : V n →L[ℝ] V (n + 1) :=
    { toFun := fun u => insertV i u 0
      map_add' := fun u v => by simpa using insertV_add i u v 0 0
      map_smul' := fun r u => by simpa using insertV_smul i r u 0
      cont := (continuous_insertV i).comp (continuous_id.prodMk continuous_const) }
  have heq : (fun u : V n => insertV i u c) = fun u => L u + c • axis i := by
    ext u k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · simp [L, axis, insertV_apply_self, EuclideanSpace.single]
    · simp [L, axis, insertV_apply_succAbove, EuclideanSpace.single]
  rw [heq]
  exact L.contDiff.add contDiff_const

private theorem insertV_eq_add_axis (i : Fin (n + 1)) (u : V n) (t₀ t : ℝ) :
    insertV i u t = insertV i u t₀ + (t - t₀) • axis i := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp [axis, insertV_apply_self, EuclideanSpace.single]
  · simp [axis, insertV_apply_succAbove, EuclideanSpace.single]

private theorem measurable_indicator_of_continuousOn_open {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {U : Set α} (hU : IsOpen U)
    {f : α → ℝ} (hf : ContinuousOn f U) : Measurable (U.indicator f) := by
  classical
  refine measurable_of_isOpen fun V hV => ?_
  have hpre : U.indicator f ⁻¹' V =
      (U ∩ f ⁻¹' V) ∪ (if (0 : ℝ) ∈ V then Uᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ U
    · simp [hx]
    · by_cases h0 : (0 : ℝ) ∈ V <;> simp [hx, h0]
  rw [hpre]
  have hopen1 : IsOpen (U ∩ f ⁻¹' V) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxU, hxV⟩
    have hc : ContinuousAt f x := hf.continuousAt (hU.mem_nhds hxU)
    filter_upwards [hU.mem_nhds hxU, hc.eventually (hV.mem_nhds hxV)] with z hzU hzV
    exact ⟨hzU, hzV⟩
  refine hopen1.measurableSet.union ?_
  split_ifs
  · exact hU.measurableSet.compl
  · exact MeasurableSet.empty

private theorem hasDerivAt_insertV_t (i : Fin (n + 1)) (u : V n) {F : Func (n + 1)}
    (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (insertV i u s)) (partialAt i F (insertV i u t)) t := by
  have hline : HasDerivAt (fun s : ℝ => insertV i u s) (axis i) t := by
    have heq : (fun s : ℝ => insertV i u s) = fun s => insertV i u 0 + s • axis i := by
      funext s; simpa using insertV_eq_add_axis i u 0 s
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (axis i)).const_add (insertV i u 0)
  have hFd : HasFDerivAt F (fderiv ℝ F (insertV i u t)) (insertV i u t) :=
    (hF.differentiable (by simp) _).hasFDerivAt
  exact hFd.comp_hasDerivAt t hline

private theorem hasDerivAt_sd_insertV (i : Fin (n + 1)) (u : V n) {Ω : Set (V (n + 1))}
    {t : ℝ} (hsd : DifferentiableAt ℝ (sd Ω) (insertV i u t)) :
    HasDerivAt (fun s : ℝ => sd Ω (insertV i u s)) (-(normal Ω (insertV i u t) i)) t := by
  have hline : HasDerivAt (fun s : ℝ => insertV i u s) (axis i) t := by
    have heq : (fun s : ℝ => insertV i u s) = fun s => insertV i u 0 + s • axis i := by
      funext s; simpa using insertV_eq_add_axis i u 0 s
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (axis i)).const_add (insertV i u 0)
  have hcomp := hsd.hasFDerivAt.comp_hasDerivAt t hline
  have heval : fderiv ℝ (sd Ω) (insertV i u t) (axis i) = -(normal Ω (insertV i u t) i) := by
    have hn := Variation.normal_eval Ω (insertV i u t) (axis i)
    have hin : ⟪normal Ω (insertV i u t), axis i⟫ = normal Ω (insertV i u t) i := by
      rw [axis, EuclideanSpace.inner_single_right]; simp
    linarith
  rwa [heval] at hcomp

/-! ## Local boundary graph chart and normal-gradient identities -/

/-- Local boundary graph chart around `y ∈ frontier Ω` in coordinate `i` where `normal Ω y i ≠ 0`. -/
structure LocalChart (Ω : Set (V (n + 1))) (y : V (n + 1)) where
  i : Fin (n + 1)
  sgn : ℝ
  hsgn : sgn = 1 ∨ sgn = -1
  U : Set (V n)
  hU : IsOpen U
  a : ℝ
  b : ℝ
  hab : a < b
  W : Set (V (n + 1))
  hW_eq : W = {x : V (n + 1) | projV i x ∈ U ∧ x i ∈ Ioo a b}
  hW_open : IsOpen W
  hyW : y ∈ W
  h : V n → ℝ
  hh_c1 : ContDiffOn ℝ 1 h U
  hh_meas : Measurable h
  hh_range : ∀ u ∈ U, h u ∈ Ioo a b
  hmem_Ω : ∀ u ∈ U, ∀ t ∈ Ioo a b,
    insertV i u t ∈ Ω ↔ sgn * (t - h u) < 0
  hmem_fr : ∀ u ∈ U, ∀ t ∈ Ioo a b,
    insertV i u t ∈ frontier Ω ↔ t = h u
  hnormal_i : ∀ u ∈ U,
    Real.sqrt (1 + ‖gradient h u‖ ^ 2) * normal Ω (graphMap i h u) i = sgn
  hnormal_tan : ∀ u ∈ U, ∀ k : Fin n,
    Real.sqrt (1 + ‖gradient h u‖ ^ 2) * normal Ω (graphMap i h u) (i.succAbove k) =
      -sgn * gradient h u k

private theorem exists_localChart {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {y : V (n + 1)} (hy : y ∈ frontier Ω) : Nonempty (LocalChart Ω y) := by
  have ho : IsOpen Ω := hΩ.2.2.1
  have hcompl : Ωᶜ.Nonempty := ⟨y, outside_frontier ho hy⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), normal Ω y i ≠ 0 := by
    by_contra! h
    have hz : normal Ω y = 0 := by ext j; exact h j
    simpa [hz] using normal_norm hΩ hy
  let sgn : ℝ := if 0 < normal Ω y i then 1 else -1
  have hsgn : sgn = 1 ∨ sgn = -1 := by
    unfold sgn; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hsgn_pos : 0 < sgn * normal Ω y i := by
    unfold sgn
    split_ifs with hp
    · simpa using hp
    · have hneg : normal Ω y i < 0 := lt_of_le_of_ne (not_lt.mp hp) hi
      linarith
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with h | h <;> simp [h]
  obtain ⟨l, hl_c1, hl_y, hl_iff⟩ := Variation.implicit_hit (P := id) (U := fun _ => axis i)
    (p := y) (s := 0) hΩ contDiffAt_id contDiffAt_const (by simpa using hy)
    (by simpa [axis, EuclideanSpace.inner_single_left] using hi)
  let h₀ : V n → ℝ := fun u => y i + l (insertV i u (y i))
  have hh₀_c1_at : ContDiffAt ℝ 1 h₀ (projV i y) := by
    have haff : ContDiffAt ℝ 1 (fun u : V n => insertV i u (y i)) (projV i y) :=
      ((contDiff_insertV_affine i (y i)).of_le (by simp)).contDiffAt
    have hcomp : ContDiffAt ℝ 1 (fun u : V n => l (insertV i u (y i))) (projV i y) := by
      have h1 := hl_c1
      rw [← insertV_projV i y] at h1
      exact h1.comp (projV i y) haff
    exact contDiffAt_const.add hcomp
  have hh₀_y : h₀ (projV i y) = y i := by
    simp [h₀, insertV_projV, hl_y]
  -- Neighborhood where sd is C¹ and sgn * normal Ω x i > 0
  have hsd_ev : ∀ᶠ x in 𝓝 y, ContDiffAt ℝ 1 (sd Ω) x :=
    ((hΩ.2.2.2.2 y hy).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
  have hnorm_ev : ∀ᶠ x in 𝓝 y, 0 < sgn * normal Ω x i := by
    have hc : ContinuousAt (fun x => sgn * normal Ω x i) y :=
      continuousAt_const.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).continuousAt.comp
          (normal_continuous hΩ hy))
    exact hc.eventually (lt_mem_nhds hsgn_pos)
  -- Translate hl_iff into (u, t) coordinates around (projV i y, y i)
  have hmap_cont : Continuous (fun p : V n × ℝ => (insertV i p.1 (y i), p.2 - y i)) :=
    ((continuous_insertV i).comp (continuous_fst.prodMk continuous_const)).prodMk
      (continuous_snd.sub continuous_const)
  have hmap_at : (insertV i (projV i y) (y i), y i - y i) = (y, 0) := by
    simp [insertV_projV]
  have hiff_ut : ∀ᶠ p : V n × ℝ in 𝓝 (projV i y, y i),
      sd Ω (insertV i p.1 p.2) = 0 ↔ h₀ p.1 = p.2 := by
    have h1 := ((hmap_cont.continuousAt (x := (projV i y, y i))).tendsto.mono_right (by rw [hmap_at])).eventually hl_iff
    filter_upwards [h1] with p hp
    dsimp only [id] at hp
    have heq : insertV i p.1 (y i) + (p.2 - y i) • axis i = insertV i p.1 p.2 :=
      (insertV_eq_add_axis i p.1 (y i) p.2).symm
    rw [heq] at hp
    rw [hp]
    dsimp only [h₀]
    constructor <;> intro h <;> linarith
  have hsd_ut : ∀ᶠ p : V n × ℝ in 𝓝 (projV i y, y i),
      ContDiffAt ℝ 1 (sd Ω) (insertV i p.1 p.2) ∧ 0 < sgn * normal Ω (insertV i p.1 p.2) i := by
    have ht : Tendsto (fun p : V n × ℝ => insertV i p.1 p.2) (𝓝 (projV i y, y i)) (𝓝 y) := by
      have hc := (continuous_insertV i).continuousAt (x := (projV i y, y i))
      simpa [insertV_projV] using hc.tendsto
    exact ht.eventually (hsd_ev.and hnorm_ev)
  have hbox_ev := hiff_ut.and hsd_ut
  rw [nhds_prod_eq] at hbox_ev
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp hbox_ev
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hB
  -- Shrink U = ball (projV i y) r so h₀ is C¹ on U, U ⊆ A, and h₀(u) ∈ Ioo (y i - δ) (y i + δ)
  have hh₀_ev : ∀ᶠ u in 𝓝 (projV i y), ContDiffAt ℝ 1 h₀ u := hh₀_c1_at.eventually (by simp)
  have hh₀_in : ∀ᶠ u in 𝓝 (projV i y), h₀ u ∈ Ioo (y i - δ) (y i + δ) := by
    have hopen_Ioo : IsOpen (Ioo (y i - δ) (y i + δ)) := isOpen_Ioo
    have hmem_Ioo : h₀ (projV i y) ∈ Ioo (y i - δ) (y i + δ) := by
      rw [hh₀_y]; constructor <;> linarith
    exact hh₀_c1_at.continuousAt.eventually (hopen_Ioo.mem_nhds hmem_Ioo)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hA (hh₀_ev.and hh₀_in))
  let U : Set (V n) := ball (projV i y) r
  let a : ℝ := y i - δ
  let b : ℝ := y i + δ
  let W : Set (V (n + 1)) := {x | projV i x ∈ U ∧ x i ∈ Ioo a b}
  let h : V n → ℝ := U.indicator h₀
  have hU_open : IsOpen U := isOpen_ball
  have hW_open : IsOpen W :=
    (hU_open.preimage (continuous_projV i)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i))
  have hyW : y ∈ W := ⟨mem_ball_self hr_pos, by dsimp [a, b]; constructor <;> linarith⟩
  have hball_eq : Ioo a b = ball (y i) δ := by
    ext t
    simp only [mem_Ioo, mem_ball, Real.dist_eq, abs_sub_lt_iff, a, b]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hh_eq_U : ∀ u ∈ U, h u = h₀ u := fun u hu => indicator_of_mem hu h₀
  have hh_c1_at : ∀ u ∈ U, ContDiffAt ℝ 1 h u := fun u hu => by
    have heq : h =ᶠ[𝓝 u] h₀ := Filter.Eventually.mono (hU_open.mem_nhds hu) fun v hv => indicator_of_mem hv h₀
    exact (hr_sub hu).2.1.congr_of_eventuallyEq heq
  have hh_c1 : ContDiffOn ℝ 1 h U := fun u hu => (hh_c1_at u hu).contDiffWithinAt
  have hh_meas : Measurable h :=
    measurable_indicator_of_continuousOn_open hU_open (fun u hu => (hr_sub hu).2.1.continuousAt.continuousWithinAt)
  have hh_range : ∀ u ∈ U, h u ∈ Ioo a b := fun u hu => by
    rw [hh_eq_U u hu]; exact (hr_sub hu).2.2
  have hbox_prop : ∀ u ∈ U, ∀ t ∈ Ioo a b,
      (sd Ω (insertV i u t) = 0 ↔ h u = t) ∧
      ContDiffAt ℝ 1 (sd Ω) (insertV i u t) ∧
      0 < sgn * normal Ω (insertV i u t) i := by
    intro u hu t ht
    have hAB_ut := hAB (show (u, t) ∈ A ×ˢ B from ⟨(hr_sub hu).1, hδ_sub (hball_eq ▸ ht)⟩)
    rw [hh_eq_U u hu]
    exact hAB_ut
  have hmem_fr : ∀ u ∈ U, ∀ t ∈ Ioo a b, insertV i u t ∈ frontier Ω ↔ t = h u := by
    intro u hu t ht
    have hiff := (hbox_prop u hu t ht).1
    constructor
    · intro hfr
      exact (hiff.mp (sd_boundary hfr)).symm
    · intro heq
      exact Jet.frontier_of_sd hΩ (hiff.mpr heq.symm)
  have hmem_Ω : ∀ u ∈ U, ∀ t ∈ Ioo a b, insertV i u t ∈ Ω ↔ sgn * (t - h u) < 0 := by
    intro u hu t ht
    -- Consider g(s) = sgn * sd Ω (insertV i u s), strictly decreasing on Ioo a b with g(h u) = 0
    let g : ℝ → ℝ := fun s => sgn * sd Ω (insertV i u s)
    have hg_deriv : ∀ s ∈ Ioo a b,
        HasDerivAt g (-(sgn * normal Ω (insertV i u s) i)) s := by
      intro s hs
      have hsd := ((hbox_prop u hu s hs).2.1.differentiableAt one_ne_zero)
      simpa [g, mul_neg] using (hasDerivAt_sd_insertV i u hsd).const_mul sgn
    have hg_strictAnti : StrictAntiOn g (Ioo a b) :=
      strictAntiOn_of_deriv_neg (convex_Ioo a b)
        (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Ioo] at hs
          rw [(hg_deriv s hs).deriv]
          linarith [(hbox_prop u hu s hs).2.2])
    have hg_zero : g (h u) = 0 := by
      dsimp only [g]
      rw [(hbox_prop u hu (h u) (hh_range u hu)).1.mpr rfl, mul_zero]
    rw [← sd_positive ho hcompl]
    rcases hsgn with hs1 | hs1
    · have hgt : 0 < sd Ω (insertV i u t) ↔ 0 < g t := by simp [g, hs1]
      rw [hgt, hs1, one_mul]
      constructor
      · intro hpos
        by_contra hge
        have hle : h u ≤ t := by linarith
        rcases hle.eq_or_lt with rfl | hlt
        · linarith
        · have := hg_strictAnti (hh_range u hu) ht hlt
          linarith
      · intro hlt
        have := hg_strictAnti ht (hh_range u hu) (by linarith)
        linarith
    · have hgt : 0 < sd Ω (insertV i u t) ↔ g t < 0 := by simp [g, hs1]
      rw [hgt, hs1]
      constructor
      · intro hneg
        by_contra hge
        have hle : t ≤ h u := by linarith
        rcases hle.eq_or_lt with rfl | hlt
        · linarith
        · have := hg_strictAnti ht (hh_range u hu) hlt
          linarith
      · intro hlt
        have := hg_strictAnti (hh_range u hu) ht (by linarith)
        linarith
  -- Compute gradient h u in terms of normal Ω (graphMap i h u)
  have hgrad_rel : ∀ u ∈ U, ∀ k : Fin n,
      normal Ω (graphMap i h u) (i.succAbove k) = -(normal Ω (graphMap i h u) i) * gradient h u k := by
    intro u hu k
    have hfr_u : graphMap i h u ∈ frontier Ω :=
      (hmem_fr u hu (h u) (hh_range u hu)).mpr rfl
    have hsd_diff : DifferentiableAt ℝ (sd Ω) (graphMap i h u) :=
      (hbox_prop u hu (h u) (hh_range u hu)).2.1.differentiableAt one_ne_zero
    have hh_diff : DifferentiableAt ℝ h u := (hh_c1_at u hu).differentiableAt one_ne_zero
    -- Differentiate t ↦ sd Ω (graphMap i h (u + t • axis k)) = 0 at t = 0
    have hconst0 : (fun t : ℝ => sd Ω (graphMap i h (u + t • axis k))) =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
      have hc_line : ContinuousAt (fun t : ℝ => u + t • axis k) 0 := by fun_prop
      have hmem0 : u + (0 : ℝ) • axis k ∈ U := by simpa using hu
      filter_upwards [hc_line.eventually (hU_open.mem_nhds hmem0)] with t ht
      exact (hbox_prop (u + t • axis k) ht (h (u + t • axis k)) (hh_range _ ht)).1.mpr rfl
    have hline_u : HasDerivAt (fun t : ℝ => u + t • axis k) (axis k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis k)).const_add u
    have hline_h : HasDerivAt (fun t : ℝ => h (u + t • axis k)) (gradient h u k) 0 := by
      have hh_diff' : HasFDerivAt h (fderiv ℝ h u) (u + (0 : ℝ) • axis k) := by
        simpa using hh_diff.hasFDerivAt
      have h1 := hh_diff'.comp_hasDerivAt (0 : ℝ) hline_u
      have heval : fderiv ℝ h u (axis k) = gradient h u k := by
        rw [← inner_gradient_left, axis, EuclideanSpace.inner_single_right]
        simp
      rwa [heval] at h1
    have hline_G : HasDerivAt (fun t : ℝ => graphMap i h (u + t • axis k))
        (insertV i (axis k) (gradient h u k)) 0 := by
      have heq : (fun t : ℝ => graphMap i h (u + t • axis k)) =
          fun t => insertV i (u + t • axis k) 0 + (h (u + t • axis k)) • axis i := by
        funext t; simpa [graphMap] using insertV_eq_add_axis i (u + t • axis k) 0 (h (u + t • axis k))
      rw [heq]
      let L : V n →L[ℝ] V (n + 1) :=
        { toFun := fun v => insertV i v 0
          map_add' := fun v w => by simpa using insertV_add i v w 0 0
          map_smul' := fun c v => by simpa using insertV_smul i c v 0
          cont := (continuous_insertV i).comp (continuous_id.prodMk continuous_const) }
      have hpart1 : HasDerivAt (fun t : ℝ => L (u + t • axis k)) (L (axis k)) 0 :=
        L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline_u
      have hpart2 : HasDerivAt (fun t : ℝ => h (u + t • axis k) • axis i) (gradient h u k • axis i) 0 :=
        hline_h.smul_const (axis i)
      have hsum := hpart1.add hpart2
      have hv : L (axis k) + gradient h u k • axis i = insertV i (axis k) (gradient h u k) := by
        simpa [L] using (insertV_eq_add_axis i (axis k) 0 (gradient h u k)).symm
      rwa [hv] at hsum
    have hsd_d0 : HasDerivAt (fun t : ℝ => sd Ω (graphMap i h (u + t • axis k)))
        (fderiv ℝ (sd Ω) (graphMap i h u) (insertV i (axis k) (gradient h u k))) 0 := by
      have hG0 : graphMap i h (u + (0 : ℝ) • axis k) = graphMap i h u := by simp
      have hsd' : HasFDerivAt (sd Ω) (fderiv ℝ (sd Ω) (graphMap i h u))
          (graphMap i h (u + (0 : ℝ) • axis k)) := by rw [hG0]; exact hsd_diff.hasFDerivAt
      exact hsd'.comp_hasDerivAt 0 hline_G
    have hzero : fderiv ℝ (sd Ω) (graphMap i h u) (insertV i (axis k) (gradient h u k)) = 0 := by
      have h0 : HasDerivAt (fun t : ℝ => sd Ω (graphMap i h (u + t • axis k))) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hconst0
      exact hsd_d0.unique h0
    have hinner0 : ⟪normal Ω (graphMap i h u), insertV i (axis k) (gradient h u k)⟫ = 0 := by
      rw [Variation.normal_eval, hzero, neg_zero]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succAbove _ i] at hinner0
    simp only [star_trivial, insertV_apply_self, insertV_apply_succAbove] at hinner0
    have hsum_k : (∑ j : Fin n, axis k j * normal Ω (graphMap i h u) (i.succAbove j)) =
        normal Ω (graphMap i h u) (i.succAbove k) := by
      rw [Finset.sum_eq_single k]
      · simp [axis, EuclideanSpace.single]
      · intro j _ hjk
        simp [axis, EuclideanSpace.single, hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum_k] at hinner0
    linarith
  have hnormal_i : ∀ u ∈ U,
      Real.sqrt (1 + ‖gradient h u‖ ^ 2) * normal Ω (graphMap i h u) i = sgn := by
    intro u hu
    have hfr_u : graphMap i h u ∈ frontier Ω :=
      (hmem_fr u hu (h u) (hh_range u hu)).mpr rfl
    have hnorm1 : ‖normal Ω (graphMap i h u)‖ ^ 2 = 1 := by
      rw [normal_norm hΩ hfr_u, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ i] at hnorm1
    have hsum_sq : (∑ k : Fin n, ‖normal Ω (graphMap i h u) (i.succAbove k)‖ ^ 2) =
        (normal Ω (graphMap i h u) i) ^ 2 * ‖gradient h u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hgrad_rel u hu k, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    rw [hsum_sq, Real.norm_eq_abs, sq_abs] at hnorm1
    have hfac : (1 + ‖gradient h u‖ ^ 2) * (normal Ω (graphMap i h u) i) ^ 2 = 1 := by
      linarith
    have hsq_eq : (Real.sqrt (1 + ‖gradient h u‖ ^ 2) * (sgn * normal Ω (graphMap i h u) i)) ^ 2 = 1 := by
      have hs : Real.sqrt (1 + ‖gradient h u‖ ^ 2) ^ 2 = 1 + ‖gradient h u‖ ^ 2 :=
        Real.sq_sqrt (by positivity)
      calc
        (Real.sqrt (1 + ‖gradient h u‖ ^ 2) * (sgn * normal Ω (graphMap i h u) i)) ^ 2
            = Real.sqrt (1 + ‖gradient h u‖ ^ 2) ^ 2 * (sgn * sgn) * (normal Ω (graphMap i h u) i) ^ 2 := by
              ring
        _ = (1 + ‖gradient h u‖ ^ 2) * 1 * (normal Ω (graphMap i h u) i) ^ 2 := by
              rw [hs, hsgn_sq]
        _ = 1 := by linarith
    have hpos_prod : 0 ≤ Real.sqrt (1 + ‖gradient h u‖ ^ 2) * (sgn * normal Ω (graphMap i h u) i) :=
      mul_nonneg (Real.sqrt_nonneg _) (hbox_prop u hu (h u) (hh_range u hu)).2.2.le
    have heq1 : Real.sqrt (1 + ‖gradient h u‖ ^ 2) * (sgn * normal Ω (graphMap i h u) i) = 1 := by
      nlinarith
    calc
      Real.sqrt (1 + ‖gradient h u‖ ^ 2) * normal Ω (graphMap i h u) i
          = sgn * (Real.sqrt (1 + ‖gradient h u‖ ^ 2) * (sgn * normal Ω (graphMap i h u) i)) := by
            linear_combination (Real.sqrt (1 + ‖gradient h u‖ ^ 2) * normal Ω (graphMap i h u) i) * hsgn_sq.symm
      _ = sgn * 1 := by rw [heq1]
      _ = sgn := mul_one sgn
  have hnormal_tan : ∀ u ∈ U, ∀ k : Fin n,
      Real.sqrt (1 + ‖gradient h u‖ ^ 2) * normal Ω (graphMap i h u) (i.succAbove k) =
        -sgn * gradient h u k := by
    intro u hu k
    rw [hgrad_rel u hu k]
    have hi_eq := hnormal_i u hu
    calc
      Real.sqrt (1 + ‖gradient h u‖ ^ 2) * (-(normal Ω (graphMap i h u) i) * gradient h u k)
          = -(Real.sqrt (1 + ‖gradient h u‖ ^ 2) * normal Ω (graphMap i h u) i) * gradient h u k := by ring
      _ = -sgn * gradient h u k := by rw [hi_eq]
  exact ⟨⟨i, sgn, hsgn, U, hU_open, a, b, by dsimp [a, b]; linarith, W, rfl, hW_open, hyW,
    h, hh_c1, hh_meas, hh_range, hmem_Ω, hmem_fr, hnormal_i, hnormal_tan⟩⟩

/-! ## Local divergence theorem in a boundary graph chart -/

/-- Exact 1D FTC evaluation along the normal fiber of a local graph chart. -/
private theorem chart_fiber_ftc {Ω : Set (V (n + 1))} {y : V (n + 1)} (C : LocalChart Ω y)
    {F : Func (n + 1)} (hF : ContDiff ℝ ∞ F) (hsupp : tsupport F ⊆ C.W)
    {u : V n} (hu : u ∈ C.U) :
    (∫ t : ℝ, Ω.indicator (partialAt C.i F) (insertV C.i u t)) =
      C.sgn • F (graphMap C.i C.h u) := by
  have hFa : F (insertV C.i u C.a) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hm => ?_
    have hW := hsupp hm
    rw [C.hW_eq] at hW
    simp [insertV_apply_self] at hW
  have hFb : F (insertV C.i u C.b) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hm => ?_
    have hW := hsupp hm
    rw [C.hW_eq] at hW
    simp [insertV_apply_self] at hW
  have hzero_out : ∀ t : ℝ, t ∉ Ioo C.a C.b → partialAt C.i F (insertV C.i u t) = 0 := by
    intro t ht
    have hnot : insertV C.i u t ∉ tsupport F := fun hm => by
      have hW := hsupp hm
      rw [C.hW_eq] at hW
      exact ht (by simpa [insertV_apply_self] using hW.2)
    have hev : F =ᶠ[𝓝 (insertV C.i u t)] (fun _ => 0) :=
      Filter.Eventually.mono ((isClosed_tsupport F).isOpen_compl.mem_nhds hnot) fun z hz =>
        image_eq_zero_of_notMem_tsupport hz
    have hd : fderiv ℝ F (insertV C.i u t) = 0 := by
      simpa using (hasFDerivAt_const (0 : ℂ) (insertV C.i u t)).congr_of_eventuallyEq hev |>.fderiv
    simp [partialAt, hd]
  have hhu := C.hh_range u hu
  have hcont : Continuous (fun t : ℝ => partialAt C.i F (insertV C.i u t)) :=
    (smooth_partial hF C.i).continuous.comp ((continuous_insertV C.i).comp (continuous_const.prodMk continuous_id))
  rcases C.hsgn with hs1 | hs1
  · have hind : ∀ t : ℝ, Ω.indicator (partialAt C.i F) (insertV C.i u t) =
        (Ioo C.a (C.h u)).indicator (fun s => partialAt C.i F (insertV C.i u s)) t := by
      intro t
      by_cases ht : t ∈ Ioo C.a C.b
      · have hmem : insertV C.i u t ∈ Ω ↔ t < C.h u := by
          rw [C.hmem_Ω u hu t ht, hs1, one_mul, sub_neg]
        by_cases hlt : t < C.h u
        · rw [indicator_of_mem (hmem.mpr hlt),
            indicator_of_mem (show t ∈ Ioo C.a (C.h u) from ⟨ht.1, hlt⟩)]
        · rw [indicator_of_notMem (mt hmem.mp hlt),
            indicator_of_notMem (show t ∉ Ioo C.a (C.h u) from fun h => hlt h.2)]
      · have h0 := hzero_out t ht
        have hnot2 : t ∉ Ioo C.a (C.h u) := fun h => ht ⟨h.1, h.2.trans hhu.2⟩
        rw [indicator_of_notMem hnot2]
        by_cases hmem : insertV C.i u t ∈ Ω <;> simp [hmem, h0]
    simp_rw [hind]
    rw [integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hhu.1.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_insertV_t C.i u hF t)
      (hcont.intervalIntegrable C.a (C.h u))
    rw [hftc, hFa, sub_zero, hs1, one_smul]
    rfl
  · have hind : ∀ t : ℝ, Ω.indicator (partialAt C.i F) (insertV C.i u t) =
        (Ioo (C.h u) C.b).indicator (fun s => partialAt C.i F (insertV C.i u s)) t := by
      intro t
      by_cases ht : t ∈ Ioo C.a C.b
      · have hmem : insertV C.i u t ∈ Ω ↔ C.h u < t := by
          rw [C.hmem_Ω u hu t ht, hs1]; constructor <;> intro h <;> linarith
        by_cases hgt : C.h u < t
        · rw [indicator_of_mem (hmem.mpr hgt),
            indicator_of_mem (show t ∈ Ioo (C.h u) C.b from ⟨hgt, ht.2⟩)]
        · rw [indicator_of_notMem (mt hmem.mp hgt),
            indicator_of_notMem (show t ∉ Ioo (C.h u) C.b from fun h => hgt h.1)]
      · have h0 := hzero_out t ht
        have hnot2 : t ∉ Ioo (C.h u) C.b := fun h => ht ⟨hhu.1.trans h.1, h.2⟩
        rw [indicator_of_notMem hnot2]
        by_cases hmem : insertV C.i u t ∈ Ω <;> simp [hmem, h0]
    simp_rw [hind]
    rw [integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hhu.2.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_insertV_t C.i u hF t)
      (hcont.intervalIntegrable (C.h u) C.b)
    rw [hftc, hFb, zero_sub, hs1, neg_one_smul]
    rfl

/-- Boundary integral reduction to `U` for any smooth `F` with `tsupport F ⊆ C.W`. -/
private theorem chart_boundary_integral {Ω : Set (V (n + 1))} {y : V (n + 1)} (C : LocalChart Ω y)
    (hΩ : Domain Ω) {F : Func (n + 1)} (hF : ContDiff ℝ ∞ F) (hsupp : tsupport F ⊆ C.W)
    (j : Fin (n + 1)) :
    (∫ z, F z * ((normal Ω z j : ℝ) : ℂ) ∂area Ω) =
      ∫ u in C.U, (Real.sqrt (1 + ‖gradient C.h u‖ ^ 2) * normal Ω (graphMap C.i C.h u) j) •
        F (graphMap C.i C.h u) := by
  have hsub_fr : graphMap C.i C.h '' C.U ⊆ frontier Ω := by
    rintro _ ⟨u, hu, rfl⟩
    exact (C.hmem_fr u hu (C.h u) (C.hh_range u hu)).mpr rfl
  have hinter_eq : frontier Ω ∩ C.W = graphMap C.i C.h '' C.U := by
    ext x
    constructor
    · rintro ⟨hfr, hxW⟩
      rw [C.hW_eq] at hxW
      have hx_eq : insertV C.i (projV C.i x) (x C.i) = x := insertV_projV C.i x
      have ht : x C.i = C.h (projV C.i x) := (C.hmem_fr (projV C.i x) hxW.1 (x C.i) hxW.2).mp (hx_eq.symm ▸ hfr)
      exact ⟨projV C.i x, hxW.1, by simp [graphMap, ← ht, hx_eq]⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨hsub_fr ⟨u, hu, rfl⟩, ?_⟩
      rw [C.hW_eq]
      exact ⟨by simpa [graphMap, projV_insertV] using hu,
        by simpa [graphMap, insertV_apply_self] using C.hh_range u hu⟩
  have hG_meas : MeasurableSet (graphMap C.i C.h '' C.U) := by
    rw [← hinter_eq]
    exact isClosed_frontier.measurableSet.inter C.hW_open.measurableSet
  have hrestrict : (∫ z, F z * ((normal Ω z j : ℝ) : ℂ) ∂area Ω) =
      ∫ z in graphMap C.i C.h '' C.U, F z * ((normal Ω z j : ℝ) : ℂ) ∂area Ω := by
    rw [← integral_indicator hG_meas]
    refine integral_congr_ae ?_
    filter_upwards [Boundary.wall_ae Ω] with z hz
    by_cases hmem : z ∈ graphMap C.i C.h '' C.U
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem]
      have hzW : z ∉ C.W := fun hw => hmem (hinter_eq ▸ ⟨hz, hw⟩)
      have hFz : F z = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hzW (hsupp hm))
      simp [hFz]
  rw [hrestrict]
  have hae : AEStronglyMeasurable (fun z => F z * ((normal Ω z j : ℝ) : ℂ))
      ((area Ω).restrict (graphMap C.i C.h '' C.U)) := by
    have hmem_t : MemLp (fun z => F z * ((normal Ω z j : ℝ) : ℂ)) 2 (area Ω) :=
      Boundary.test_mem hΩ j hF.continuous
    exact hmem_t.aestronglyMeasurable.restrict
  rw [integral_graphMap C.i C.hU C.hh_c1 C.hh_meas hsub_fr hae]
  refine setIntegral_congr_fun C.hU.measurableSet fun u _ => ?_
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- Local Gauss divergence theorem for smooth compactly supported `F` with `tsupport F ⊆ C.W`. -/
private theorem divergence_chart {Ω : Set (V (n + 1))} (hΩ : Domain Ω) {y : V (n + 1)}
    (C : LocalChart Ω y) {F : Func (n + 1)} (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) (hsupp : tsupport F ⊆ C.W) (j : Fin (n + 1)) :
    (∫ x, partialAt j F x ∂dx Ω) =
      ∫ z, F z * ((normal Ω z j : ℝ) : ℂ) ∂area Ω := by
  classical
  have ho := hΩ.2.2.1
  have hpartial_supp : tsupport (partialAt j F) ⊆ tsupport F := by
    refine closure_minimal ?_ (isClosed_tsupport F)
    intro x hx
    by_contra hnot
    have hev : F =ᶠ[𝓝 x] (fun _ => 0) :=
      Filter.Eventually.mono ((isClosed_tsupport F).isOpen_compl.mem_nhds hnot) fun z hz =>
        image_eq_zero_of_notMem_tsupport hz
    have hd : fderiv ℝ F x = 0 := by
      simpa using (hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq hev |>.fderiv
    exact hx (by simp [partialAt, hd])
  have hpartial_compact : HasCompactSupport (partialAt j F) :=
    HasCompactSupport.of_support_subset_isCompact hc (subset_closure.trans hpartial_supp)
  have hpartial_int : Integrable (Ω.indicator (partialAt j F)) volume :=
    ((smooth_partial hF j).continuous.integrable_of_hasCompactSupport hpartial_compact).indicator ho.measurableSet
  -- K_U = projV C.i '' tsupport F is compact and contained in C.U
  let K_U : Set (V n) := projV C.i '' tsupport F
  have hKU_comp : IsCompact K_U := hc.image (continuous_projV C.i)
  have hKU_sub : K_U ⊆ C.U := by
    rintro _ ⟨x, hx, rfl⟩
    have hxW := hsupp hx
    rw [C.hW_eq] at hxW
    exact hxW.1
  rw [chart_boundary_integral C hΩ hF hsupp j]
  unfold dx
  rw [← integral_indicator ho.measurableSet, integral_split C.i _ hpartial_int]
  rcases Fin.eq_self_or_eq_succAbove C.i j with rfl | ⟨k, rfl⟩
  · -- Case 1: Normal coordinate `j = C.i`
    have hzero_u : ∀ u : V n, u ∉ C.U →
        (∫ t : ℝ, Ω.indicator (partialAt C.i F) (insertV C.i u t)) = 0 := by
      intro u hu
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
      have hnot : insertV C.i u t ∉ tsupport (partialAt C.i F) := fun hm => by
        have hxW := hsupp (hpartial_supp hm)
        rw [C.hW_eq] at hxW
        exact hu (by simpa [projV_insertV] using hxW.1)
      have h0 : partialAt C.i F (insertV C.i u t) = 0 := image_eq_zero_of_notMem_tsupport hnot
      by_cases hmem : insertV C.i u t ∈ Ω <;> simp [hmem, h0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_u]
    refine setIntegral_congr_fun C.hU.measurableSet fun u hu => ?_
    rw [chart_fiber_ftc C hF hsupp hu, C.hnormal_i u hu]
  · -- Case 2: Tangential coordinate `j = C.i.succAbove k` via boundary flattening `s = t - h(u)`
    let S_sgn : Set ℝ := {s : ℝ | C.sgn * s < 0}
    have hS_meas : MeasurableSet S_sgn := by
      rcases C.hsgn with hs1 | hs1
      · have : S_sgn = Iio 0 := by ext s; simp [S_sgn, hs1]
        rw [this]; exact measurableSet_Iio
      · have : S_sgn = Ioi 0 := by
          ext s; simp only [S_sgn, mem_ofPred_eq, mem_Ioi, hs1]; constructor <;> intro h <;> linarith
        rw [this]; exact measurableSet_Ioi
    -- Define flattened functions on V n × ℝ, zero outside K_U
    let G : V n → ℝ → ℂ := fun u s => if u ∈ C.U then F (insertV C.i u (s + C.h u)) else 0
    let Dtan : V n → ℝ → ℂ := fun u s =>
      if u ∈ C.U then partialAt (C.i.succAbove k) F (insertV C.i u (s + C.h u)) else 0
    let Dnor : V n → ℝ → ℂ := fun u s =>
      if u ∈ C.U then (gradient C.h u k) • partialAt C.i F (insertV C.i u (s + C.h u)) else 0
    -- Compact support bound in s: outside K_U ×ˢ Icc (-M) M, G, Dtan, Dnor vanish
    have hM_exists : ∃ M : ℝ, 0 < M ∧ ∀ u ∈ C.U, ∀ s : ℝ, |s| > M →
        insertV C.i u (s + C.h u) ∉ C.W := by
      refine ⟨C.b - C.a + 1, by linarith [C.hab], fun u hu s hs hm => ?_⟩
      rw [C.hW_eq] at hm
      have h1 := hm.2
      rw [insertV_apply_self] at h1
      have h2 := C.hh_range u hu
      have habs := lt_abs.mp hs
      rcases habs with hgt | hlt <;> linarith [h1.1, h1.2, h2.1, h2.2]
    obtain ⟨M, hM_pos, hM_out⟩ := hM_exists
    have hvanish_out : ∀ u : V n, ∀ s : ℝ, (u ∉ K_U ∨ M < |s|) →
        G u s = 0 ∧ Dtan u s = 0 ∧ Dnor u s = 0 := by
      intro u s hcond
      by_cases hu : u ∈ C.U
      · have hnotF : insertV C.i u (s + C.h u) ∉ tsupport F := by
          intro hm
          rcases hcond with huK | hsM
          · exact huK ⟨insertV C.i u (s + C.h u), hm, projV_insertV C.i u _⟩
          · exact hM_out u hu s hsM (hsupp hm)
        have hF0 : F (insertV C.i u (s + C.h u)) = 0 := image_eq_zero_of_notMem_tsupport hnotF
        have hpt0 : ∀ m : Fin (n + 1), partialAt m F (insertV C.i u (s + C.h u)) = 0 := fun m => by
          have hev : F =ᶠ[𝓝 (insertV C.i u (s + C.h u))] (fun _ => 0) :=
            Filter.Eventually.mono ((isClosed_tsupport F).isOpen_compl.mem_nhds hnotF) fun z hz =>
              image_eq_zero_of_notMem_tsupport hz
          have hd : fderiv ℝ F (insertV C.i u (s + C.h u)) = 0 := by
            simpa using (hasFDerivAt_const (0 : ℂ) _).congr_of_eventuallyEq hev |>.fderiv
          simp [partialAt, hd]
        simp [G, Dtan, Dnor, hu, hF0, hpt0]
      · simp [G, Dtan, Dnor, hu]
    -- Joint continuity of Dtan and Dnor on V n × ℝ
    have hDtan_cont : Continuous (fun p : V n × ℝ => Dtan p.1 p.2) := by
      rw [continuous_iff_continuousAt]
      intro ⟨u, s⟩
      by_cases hu : u ∈ C.U
      · have hev : (fun p : V n × ℝ => Dtan p.1 p.2) =ᶠ[𝓝 (u, s)]
            (fun p : V n × ℝ => partialAt (C.i.succAbove k) F (insertV C.i p.1 (p.2 + C.h p.1))) := by
          have hmem : {p : V n × ℝ | p.1 ∈ C.U} ∈ 𝓝 (u, s) :=
            (C.hU.preimage continuous_fst).mem_nhds hu
          filter_upwards [hmem] with p hp
          simp [Dtan, hp]
        refine ContinuousAt.congr ?_ hev.symm
        have hh_ca : ContinuousAt C.h u := (C.hh_c1 u hu).continuousWithinAt.continuousAt (C.hU.mem_nhds hu)
        have harg : ContinuousAt (fun p : V n × ℝ => insertV C.i p.1 (p.2 + C.h p.1)) (u, s) :=
          (continuous_insertV C.i).continuousAt.comp
            (continuousAt_fst.prodMk (continuousAt_snd.add (hh_ca.comp continuousAt_fst)))
        exact (smooth_partial hF (C.i.succAbove k)).continuous.continuousAt.comp harg
      · have huK : u ∉ K_U := fun hm => hu (hKU_sub hm)
        have hev : (fun p : V n × ℝ => Dtan p.1 p.2) =ᶠ[𝓝 (u, s)] (fun _ => 0) := by
          have hmem : {p : V n × ℝ | p.1 ∉ K_U} ∈ 𝓝 (u, s) :=
            (hKU_comp.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds huK
          filter_upwards [hmem] with p hp
          exact (hvanish_out p.1 p.2 (Or.inl hp)).2.1
        exact continuousAt_const.congr hev.symm
    have hDnor_cont : Continuous (fun p : V n × ℝ => Dnor p.1 p.2) := by
      rw [continuous_iff_continuousAt]
      intro ⟨u, s⟩
      by_cases hu : u ∈ C.U
      · have hev : (fun p : V n × ℝ => Dnor p.1 p.2) =ᶠ[𝓝 (u, s)]
            (fun p : V n × ℝ => (gradient C.h p.1 k) • partialAt C.i F (insertV C.i p.1 (p.2 + C.h p.1))) := by
          have hmem : {p : V n × ℝ | p.1 ∈ C.U} ∈ 𝓝 (u, s) :=
            (C.hU.preimage continuous_fst).mem_nhds hu
          filter_upwards [hmem] with p hp
          simp [Dnor, hp]
        refine ContinuousAt.congr ?_ hev.symm
        have hh_ca : ContinuousAt C.h u := (C.hh_c1 u hu).continuousWithinAt.continuousAt (C.hU.mem_nhds hu)
        have hgrad_ca : ContinuousAt (fun v => gradient C.h v k) u := by
          have hfd := (C.hh_c1.continuousOn_fderiv_of_isOpen C.hU le_rfl).continuousAt (C.hU.mem_nhds hu)
          have hdual : ContinuousAt (gradient C.h) u :=
            (InnerProductSpace.toDual ℝ (V n)).symm.continuous.continuousAt.comp hfd
          exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k).continuousAt.comp hdual
        have harg : ContinuousAt (fun p : V n × ℝ => insertV C.i p.1 (p.2 + C.h p.1)) (u, s) :=
          (continuous_insertV C.i).continuousAt.comp
            (continuousAt_fst.prodMk (continuousAt_snd.add (hh_ca.comp continuousAt_fst)))
        exact (hgrad_ca.comp continuousAt_fst).smul
          ((smooth_partial hF C.i).continuous.continuousAt.comp harg)
      · have huK : u ∉ K_U := fun hm => hu (hKU_sub hm)
        have hev : (fun p : V n × ℝ => Dnor p.1 p.2) =ᶠ[𝓝 (u, s)] (fun _ => 0) := by
          have hmem : {p : V n × ℝ | p.1 ∉ K_U} ∈ 𝓝 (u, s) :=
            (hKU_comp.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds huK
          filter_upwards [hmem] with p hp
          exact (hvanish_out p.1 p.2 (Or.inl hp)).2.2
        exact continuousAt_const.congr hev.symm
    have hK_prod_comp : IsCompact (K_U ×ˢ Icc (-M) M) := hKU_comp.prod isCompact_Icc
    have hDtan_supp : HasCompactSupport (fun p : V n × ℝ => Dtan p.1 p.2) :=
      HasCompactSupport.of_support_subset_isCompact hK_prod_comp fun ⟨u, s⟩ hp => by
        by_contra hnot
        have hcond : u ∉ K_U ∨ M < |s| := by
          by_cases hu : u ∈ K_U
          · right
            have hs : s ∉ Icc (-M) M := fun hs => hnot ⟨hu, hs⟩
            rw [mem_Icc, not_and_or, not_le, not_le] at hs
            rcases hs with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          · exact Or.inl hu
        exact hp (hvanish_out u s hcond).2.1
    have hDnor_supp : HasCompactSupport (fun p : V n × ℝ => Dnor p.1 p.2) :=
      HasCompactSupport.of_support_subset_isCompact hK_prod_comp fun ⟨u, s⟩ hp => by
        by_contra hnot
        have hcond : u ∉ K_U ∨ M < |s| := by
          by_cases hu : u ∈ K_U
          · right
            have hs : s ∉ Icc (-M) M := fun hs => hnot ⟨hu, hs⟩
            rw [mem_Icc, not_and_or, not_le, not_le] at hs
            rcases hs with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          · exact Or.inl hu
        exact hp (hvanish_out u s hcond).2.2
    -- Key slice identity: for every s : ℝ, ∫ u, (Dtan u s + Dnor u s) = 0 via ZeroTrace.integral_direction
    have hslice_zero : ∀ s : ℝ, (∫ u : V n, Dtan u s) = -(∫ u : V n, Dnor u s) := by
      intro s
      have hG_c1 : ContDiff ℝ 1 (fun u : V n => G u s) := by
        rw [contDiff_iff_contDiffAt]
        intro u
        by_cases hu : u ∈ C.U
        · have hev : (fun v : V n => G v s) =ᶠ[𝓝 u] (fun v => F (insertV C.i v (s + C.h v))) :=
            Filter.Eventually.mono (C.hU.mem_nhds hu) fun v (hv : v ∈ C.U) => by simp [G, hv]
          refine ContDiffAt.congr_of_eventuallyEq ?_ hev
          have hh_at : ContDiffAt ℝ 1 C.h u := (C.hh_c1 u hu).contDiffAt (C.hU.mem_nhds hu)
          have harg : ContDiffAt ℝ 1 (fun v : V n => insertV C.i v (s + C.h v)) u := by
            have heq : (fun v : V n => insertV C.i v (s + C.h v)) =
                fun v => insertV C.i v 0 + (s + C.h v) • axis C.i := by
              funext v; simpa using insertV_eq_add_axis C.i v 0 (s + C.h v)
            rw [heq]
            exact (((contDiff_insertV_affine C.i 0).of_le (by simp)).contDiffAt).add
              ((contDiffAt_const.add hh_at).smul contDiffAt_const)
          exact ((hF.of_le (by simp)).contDiffAt).comp u harg
        · have huK : u ∉ K_U := fun hm => hu (hKU_sub hm)
          have hev : (fun v : V n => G v s) =ᶠ[𝓝 u] (fun _ => 0) :=
            Filter.Eventually.mono (hKU_comp.isClosed.isOpen_compl.mem_nhds huK) fun v hv =>
              (hvanish_out v s (Or.inl hv)).1
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hG_comp : HasCompactSupport (fun u : V n => G u s) :=
        HasCompactSupport.of_support_subset_isCompact hKU_comp fun u hu => by
          by_contra hnot; exact hu (hvanish_out u s (Or.inl hnot)).1
      -- Global Lipschitz constant for G · s from continuous fderiv with compact support
      have hfderiv_supp : HasCompactSupport (fderiv ℝ (fun u : V n => G u s)) :=
        hG_comp.fderiv ℝ
      obtain ⟨L, hL⟩ := (hG_c1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support hfderiv_supp
      let Lnn : ℝ≥0 := ⟨max L 0, le_max_right L 0⟩
      have hG_lip : LipschitzWith Lnn (fun u : V n => G u s) :=
        lipschitzWith_of_nnNorm_fderiv_le (hG_c1.differentiable one_ne_zero) fun u => by
          change ‖fderiv ℝ (fun v => G v s) u‖ ≤ max L 0
          exact (hL u).trans (le_max_left L 0)
      -- Line derivative of G · s in direction axis k equals Dtan u s + Dnor u s
      have hline : ∀ u : V n, HasLineDerivAt ℝ (fun v => G v s) (Dtan u s + Dnor u s) u (axis k) := by
        intro u
        by_cases hu : u ∈ C.U
        · have hev : (fun v : V n => G v s) =ᶠ[𝓝 u] (fun v => F (insertV C.i v (s + C.h v))) :=
            Filter.Eventually.mono (C.hU.mem_nhds hu) fun v (hv : v ∈ C.U) => by simp [G, hv]
          have hh_diff : DifferentiableAt ℝ C.h u :=
            ((C.hh_c1 u hu).contDiffAt (C.hU.mem_nhds hu)).differentiableAt one_ne_zero
          have hline_u : HasDerivAt (fun t : ℝ => u + t • axis k) (axis k) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis k)).const_add u
          have h1 : HasDerivAt (fun t : ℝ => s + C.h (u + t • axis k)) (gradient C.h u k) 0 := by
            have hh_diff' : HasFDerivAt C.h (fderiv ℝ C.h u) (u + (0 : ℝ) • axis k) := by
              simpa using hh_diff.hasFDerivAt
            have hd := (hh_diff'.comp_hasDerivAt (0 : ℝ) hline_u).const_add s
            have heval : fderiv ℝ C.h u (axis k) = gradient C.h u k := by
              rw [← inner_gradient_left, axis, EuclideanSpace.inner_single_right]; simp
            rwa [heval] at hd
          have h2 : HasDerivAt (fun t : ℝ => insertV C.i (u + t • axis k) (s + C.h (u + t • axis k)))
              (insertV C.i (axis k) (gradient C.h u k)) 0 := by
            have heq : (fun t : ℝ => insertV C.i (u + t • axis k) (s + C.h (u + t • axis k))) =
                fun t => insertV C.i (u + t • axis k) 0 + (s + C.h (u + t • axis k)) • axis C.i := by
              funext t; simpa using insertV_eq_add_axis C.i (u + t • axis k) 0 (s + C.h (u + t • axis k))
            rw [heq]
            let Lmap : V n →L[ℝ] V (n + 1) :=
              { toFun := fun v => insertV C.i v 0
                map_add' := fun v w => by simpa using insertV_add C.i v w 0 0
                map_smul' := fun c v => by simpa using insertV_smul C.i c v 0
                cont := (continuous_insertV C.i).comp (continuous_id.prodMk continuous_const) }
            have hp1 : HasDerivAt (fun t : ℝ => Lmap (u + t • axis k)) (Lmap (axis k)) 0 :=
              Lmap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline_u
            have hp2 : HasDerivAt (fun t : ℝ => (s + C.h (u + t • axis k)) • axis C.i)
                (gradient C.h u k • axis C.i) 0 :=
              h1.smul_const (axis C.i)
            have hv : Lmap (axis k) + gradient C.h u k • axis C.i =
                insertV C.i (axis k) (gradient C.h u k) := by
              simpa [Lmap] using (insertV_eq_add_axis C.i (axis k) 0 (gradient C.h u k)).symm
            have hsum := hp1.add hp2
            rwa [hv] at hsum
          have h3 : HasDerivAt (fun t : ℝ => F (insertV C.i (u + t • axis k) (s + C.h (u + t • axis k))))
              (fderiv ℝ F (insertV C.i u (s + C.h u)) (insertV C.i (axis k) (gradient C.h u k))) 0 := by
            have hF0 : HasFDerivAt F (fderiv ℝ F (insertV C.i u (s + C.h u)))
                (insertV C.i (u + (0 : ℝ) • axis k) (s + C.h (u + (0 : ℝ) • axis k))) := by
              simpa using (hF.differentiable (by simp) _).hasFDerivAt
            exact hF0.comp_hasDerivAt (0 : ℝ) h2
          have hdecomp : insertV C.i (axis k) (gradient C.h u k) =
              axis (C.i.succAbove k) + (gradient C.h u k) • axis C.i := by
            ext m
            rcases Fin.eq_self_or_eq_succAbove C.i m with rfl | ⟨j, rfl⟩
            · simp [axis, insertV_apply_self, EuclideanSpace.single]
            · simp [axis, insertV_apply_succAbove, EuclideanSpace.single]
          have hval : fderiv ℝ F (insertV C.i u (s + C.h u)) (insertV C.i (axis k) (gradient C.h u k)) =
              Dtan u s + Dnor u s := by
            rw [hdecomp, map_add, map_smul]
            simp [Dtan, Dnor, hu, partialAt]
          rw [hval] at h3
          have hev_t : (fun t : ℝ => G (u + t • axis k) s) =ᶠ[𝓝 (0 : ℝ)]
              (fun t => F (insertV C.i (u + t • axis k) (s + C.h (u + t • axis k)))) := by
            have ht0 : Tendsto (fun t : ℝ => u + t • axis k) (𝓝 (0 : ℝ)) (𝓝 u) := by
              simpa using hline_u.continuousAt.tendsto
            exact ht0.eventually hev
          exact h3.congr_of_eventuallyEq hev_t
        · have huK : u ∉ K_U := fun hm => hu (hKU_sub hm)
          have hev : (fun v : V n => G v s) =ᶠ[𝓝 u] (fun _ => 0) :=
            Filter.Eventually.mono (hKU_comp.isClosed.isOpen_compl.mem_nhds huK) fun v hv =>
              (hvanish_out v s (Or.inl hv)).1
          have hz : Dtan u s + Dnor u s = 0 := by
            have := hvanish_out u s (Or.inl huK)
            simp [this.2.1, this.2.2]
          rw [hz]
          exact ((hasFDerivAt_const (0 : ℂ) u).congr_of_eventuallyEq hev).hasLineDerivAt (axis k)
      have hint_zero : (∫ u : V n, Dtan u s + Dnor u s) = 0 :=
        integral_direction (fun u => Dtan u s + Dnor u s) (axis k) hG_lip hG_comp
          (Eventually.of_forall hline)
      have h1i : Integrable (fun u : V n => Dtan u s) :=
        (hDtan_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hKU_comp fun u hu => by
            by_contra hnot; exact hu (hvanish_out u s (Or.inl hnot)).2.1)
      have h2i : Integrable (fun u : V n => Dnor u s) :=
        (hDnor_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hKU_comp fun u hu => by
            by_contra hnot; exact hu (hvanish_out u s (Or.inl hnot)).2.2)
      rw [integral_add h1i h2i] at hint_zero
      exact eq_neg_of_add_eq_zero_left hint_zero
    -- Relate each u-fiber of Ω.indicator (partialAt j F) to ∫ s in S_sgn, Dtan u s (shift t = s + h u)
    have hshift_tan : ∀ u : V n,
        (∫ t : ℝ, Ω.indicator (partialAt (C.i.succAbove k) F) (insertV C.i u t)) =
          ∫ s in S_sgn, Dtan u s := by
      intro u
      by_cases hu : u ∈ C.U
      · rw [← integral_add_right_eq_self _ (C.h u)]
        rw [← integral_indicator hS_meas]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        dsimp only
        by_cases hst : s + C.h u ∈ Ioo C.a C.b
        · have hmem : insertV C.i u (s + C.h u) ∈ Ω ↔ s ∈ S_sgn := by
            simpa [S_sgn, add_sub_cancel_right] using C.hmem_Ω u hu (s + C.h u) hst
          by_cases hs : s ∈ S_sgn
          · rw [indicator_of_mem (hmem.mpr hs), indicator_of_mem hs]
            simp [Dtan, hu]
          · rw [indicator_of_notMem (mt hmem.mp hs), indicator_of_notMem hs]
        · have hnot : insertV C.i u (s + C.h u) ∉ tsupport (partialAt (C.i.succAbove k) F) := fun hm => by
            have hxW := hsupp (hpartial_supp hm)
            rw [C.hW_eq] at hxW
            exact hst (by simpa [insertV_apply_self] using hxW.2)
          have h0 : partialAt (C.i.succAbove k) F (insertV C.i u (s + C.h u)) = 0 :=
            image_eq_zero_of_notMem_tsupport hnot
          by_cases hs : s ∈ S_sgn
          · by_cases hmem : insertV C.i u (s + C.h u) ∈ Ω
            · rw [indicator_of_mem hmem, indicator_of_mem hs]; simp [Dtan, hu]
            · rw [indicator_of_notMem hmem, indicator_of_mem hs]; simp [Dtan, hu, h0]
          · by_cases hmem : insertV C.i u (s + C.h u) ∈ Ω
            · rw [indicator_of_mem hmem, indicator_of_notMem hs, h0]
            · rw [indicator_of_notMem hmem, indicator_of_notMem hs]
      · have hzeroL : (∫ t : ℝ, Ω.indicator (partialAt (C.i.succAbove k) F) (insertV C.i u t)) = 0 := by
          refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
          have hnot : insertV C.i u t ∉ tsupport (partialAt (C.i.succAbove k) F) := fun hm => by
            have hxW := hsupp (hpartial_supp hm)
            rw [C.hW_eq] at hxW
            exact hu (by simpa [projV_insertV] using hxW.1)
          have h0 := image_eq_zero_of_notMem_tsupport hnot
          by_cases hmem : insertV C.i u t ∈ Ω <;> simp [hmem, h0]
        simp [hzeroL, Dtan, hu]
    -- Similarly evaluate ∫ s in S_sgn, Dnor u s via chart_fiber_ftc
    have hshift_nor : ∀ u : V n,
        (∫ s in S_sgn, Dnor u s) =
          if u ∈ C.U then (C.sgn * gradient C.h u k) • F (graphMap C.i C.h u) else 0 := by
      intro u
      by_cases hu : u ∈ C.U
      · simp only [Dnor, hu, ↓reduceIte]
        rw [integral_smul]
        have hfib : (∫ s in S_sgn, partialAt C.i F (insertV C.i u (s + C.h u))) =
            ∫ t : ℝ, Ω.indicator (partialAt C.i F) (insertV C.i u t) := by
          symm
          rw [← integral_add_right_eq_self _ (C.h u), ← integral_indicator hS_meas]
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          dsimp only
          by_cases hst : s + C.h u ∈ Ioo C.a C.b
          · have hmem : insertV C.i u (s + C.h u) ∈ Ω ↔ s ∈ S_sgn := by
              simpa [S_sgn, add_sub_cancel_right] using C.hmem_Ω u hu (s + C.h u) hst
            by_cases hs : s ∈ S_sgn
            · rw [indicator_of_mem (hmem.mpr hs), indicator_of_mem hs]
            · rw [indicator_of_notMem (mt hmem.mp hs), indicator_of_notMem hs]
          · have hnot : insertV C.i u (s + C.h u) ∉ tsupport F := fun hm => by
              have hxW := hsupp hm
              rw [C.hW_eq] at hxW
              exact hst (by simpa [insertV_apply_self] using hxW.2)
            have hev : F =ᶠ[𝓝 (insertV C.i u (s + C.h u))] (fun _ => 0) :=
              Filter.Eventually.mono ((isClosed_tsupport F).isOpen_compl.mem_nhds hnot) fun z hz =>
                image_eq_zero_of_notMem_tsupport hz
            have h0 : partialAt C.i F (insertV C.i u (s + C.h u)) = 0 := by
              have hd : fderiv ℝ F (insertV C.i u (s + C.h u)) = 0 := by
                simpa using (hasFDerivAt_const (0 : ℂ) _).congr_of_eventuallyEq hev |>.fderiv
              simp [partialAt, hd]
            by_cases hs : s ∈ S_sgn
            · by_cases hmem : insertV C.i u (s + C.h u) ∈ Ω
              · rw [indicator_of_mem hmem, indicator_of_mem hs]
              · rw [indicator_of_notMem hmem, indicator_of_mem hs, h0]
            · by_cases hmem : insertV C.i u (s + C.h u) ∈ Ω
              · rw [indicator_of_mem hmem, indicator_of_notMem hs, h0]
              · rw [indicator_of_notMem hmem, indicator_of_notMem hs]
        rw [hfib, chart_fiber_ftc C hF hsupp hu, smul_smul, mul_comm]
      · simp [Dnor, hu]
    -- Apply Fubini (`integral_integral_swap`) on volume.prod (volume.restrict S_sgn)
    have hDtan_int : Integrable (Function.uncurry Dtan) (volume.prod (volume.restrict S_sgn)) := by
      have hfull : Integrable (fun p : V n × ℝ => Dtan p.1 p.2) (volume.prod volume) :=
        hDtan_cont.integrable_of_hasCompactSupport hDtan_supp
      have hle : (volume : Measure (V n)).prod (volume.restrict S_sgn) ≤ (volume : Measure (V n)).prod volume :=
        Measure.prod_mono le_rfl Measure.restrict_le_self
      exact hfull.mono_measure hle
    have hDnor_int : Integrable (Function.uncurry Dnor) (volume.prod (volume.restrict S_sgn)) := by
      have hfull : Integrable (fun p : V n × ℝ => Dnor p.1 p.2) (volume.prod volume) :=
        hDnor_cont.integrable_of_hasCompactSupport hDnor_supp
      have hle : (volume : Measure (V n)).prod (volume.restrict S_sgn) ≤ (volume : Measure (V n)).prod volume :=
        Measure.prod_mono le_rfl Measure.restrict_le_self
      exact hfull.mono_measure hle
    calc
      (∫ u : V n, ∫ t : ℝ, Ω.indicator (partialAt (C.i.succAbove k) F) (insertV C.i u t))
          = ∫ u : V n, ∫ s in S_sgn, Dtan u s := by simp_rw [hshift_tan]
      _ = ∫ s in S_sgn, ∫ u : V n, Dtan u s := integral_integral_swap hDtan_int
      _ = ∫ s in S_sgn, -(∫ u : V n, Dnor u s) := by simp_rw [hslice_zero]
      _ = -(∫ s in S_sgn, ∫ u : V n, Dnor u s) := integral_neg _
      _ = -(∫ u : V n, ∫ s in S_sgn, Dnor u s) := by rw [integral_integral_swap hDnor_int]
      _ = ∫ u : V n, -(∫ s in S_sgn, Dnor u s) := (integral_neg _).symm
      _ = ∫ u in C.U, (-C.sgn * gradient C.h u k) • F (graphMap C.i C.h u) := by
          simp_rw [hshift_nor]
          rw [← integral_indicator C.hU.measurableSet]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          by_cases hu : u ∈ C.U
          · simp only [hu, ↓reduceIte, indicator_of_mem, neg_mul, neg_smul]
          · simp [hu]
      _ = ∫ u in C.U,
            (Real.sqrt (1 + ‖gradient C.h u‖ ^ 2) * normal Ω (graphMap C.i C.h u) (C.i.succAbove k)) •
              F (graphMap C.i C.h u) := by
          refine setIntegral_congr_fun C.hU.measurableSet fun u hu => ?_
          rw [C.hnormal_tan u hu k]

/-! ## Global Gauss Divergence Theorem via finite smooth partition of unity -/

/-- Global Gauss divergence theorem on a `Domain Ω ⊆ V (n + 1)`. -/
private theorem divergence_theorem_succ {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {F : Func (n + 1)} (hF : ContDiff ℝ ∞ F) (j : Fin (n + 1)) :
    (∫ x, partialAt j F x ∂dx Ω) =
      ∫ y, F y * ((normal Ω y j : ℝ) : ℂ) ∂area Ω := by
  have ho := hΩ.2.2.1
  have hb := hΩ.2.2.2.1
  have hvol_fr : volume (frontier Ω) = 0 := Impact.wall_null hΩ
  -- Around every point x ∈ closure Ω, pick an open ball ball x r on which divergence holds
  have hcover : ∀ x ∈ closure Ω, ∃ r : ℝ, 0 < r ∧
      ∀ G : Func (n + 1), ContDiff ℝ ∞ G → HasCompactSupport G → tsupport G ⊆ ball x r →
        (∫ z, partialAt j G z ∂dx Ω) = ∫ y, G y * ((normal Ω y j : ℝ) : ℂ) ∂area Ω := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x hxΩ
      refine ⟨r, hr, fun G hG _ hsupp => ?_⟩
      have hG_fr : ∀ y ∈ frontier Ω, G y = 0 := fun y hy =>
        image_eq_zero_of_notMem_tsupport fun hm => outside_frontier ho hy (hsub (hsupp hm))
      have hL : (∫ z, partialAt j G z ∂dx Ω) = 0 :=
        integral_deriv_zero ho hb hvol_fr hG hG_fr (axis j)
      have hR : (∫ y, G y * ((normal Ω y j : ℝ) : ℂ) ∂area Ω) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Boundary.wall_ae Ω] with y hy
        simp [hG_fr y hy]
      exact hL.trans hR.symm
    · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [ho.interior_eq]⟩
      obtain ⟨C⟩ := exists_localChart hΩ hxfr
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp C.hW_open x C.hyW
      exact ⟨r, hr, fun G hG hc hsupp => divergence_chart hΩ C hG hc (hsupp.trans hsub) j⟩
  choose r hr_pos hr_div using fun x : closure Ω => hcover x.1 x.2
  -- Extract a finite subcover of compact closure Ω by half-radius balls ball x (r x / 2)
  have hcomp : IsCompact (closure Ω) := hb.isCompact_closure
  obtain ⟨I, hI⟩ := hcomp.elim_finite_subcover (fun x : closure Ω => ball x.1 (r x / 2))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩)
  -- Build smooth bumps ψ_x with ψ_x = 1 on ball x (r x / 2) and tsupport ψ_x ⊆ closedBall x (3r/4) ⊆ ball x r
  let bump : closure Ω → ContDiffBump (0 : V (n + 1)) := fun x =>
    ⟨r x / 2, 3 * r x / 4, half_pos (hr_pos x), by linarith [hr_pos x]⟩
  let ψ : closure Ω → V (n + 1) → ℝ := fun x z => (bump x) (z - x.1)
  have hψ_smooth : ∀ x, ContDiff ℝ ∞ (ψ x) := fun x =>
    (bump x).contDiff.comp (contDiff_id.sub contDiff_const)
  have hψ_nonneg : ∀ x z, 0 ≤ ψ x z := fun x z => (bump x).nonneg
  have hψ_one : ∀ x z, z ∈ ball x.1 (r x / 2) → ψ x z = 1 := fun x z hz => by
    apply (bump x).one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact (mem_ball.mp hz).le
  have hψ_supp : ∀ x, tsupport (ψ x) ⊆ ball x.1 (r x) := fun x => by
    have hcl : closedBall x.1 (3 * r x / 4) ⊆ ball x.1 (r x) :=
      closedBall_subset_ball (by linarith [hr_pos x])
    refine (closure_minimal ?_ isClosed_closedBall).trans hcl
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    by_contra hgt
    rw [not_le] at hgt
    have h0 : ψ x z = 0 := (bump x).zero_of_le_dist (by simpa [bump, dist_zero_right] using hgt.le)
    exact hz h0
  have hψ_compact : ∀ x, HasCompactSupport (ψ x) := fun x =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x.1 (r x))
      ((subset_closure.trans (hψ_supp x)).trans ball_subset_closedBall)
  -- Total bump sum S(z) = ∑ x ∈ I, ψ x z, with S ≥ 1 on closure Ω
  let S : V (n + 1) → ℝ := fun z => ∑ x ∈ I, ψ x z
  have hS_smooth : ContDiff ℝ ∞ S := ContDiff.sum fun x _ => hψ_smooth x
  have hS_nonneg : ∀ z, 0 ≤ S z := fun z => Finset.sum_nonneg fun x _ => hψ_nonneg x z
  have hS_ge_one : ∀ z ∈ closure Ω, 1 ≤ S z := by
    intro z hz
    obtain ⟨x, hxI, hxz⟩ := mem_iUnion₂.mp (hI hz)
    calc
      (1 : ℝ) = ψ x z := (hψ_one x z hxz).symm
      _ ≤ ∑ y ∈ I, ψ y z :=
        Finset.single_le_sum (fun y _ => hψ_nonneg y z) hxI
  -- Smooth strictly positive denominator denom(z) = S(z) + b₀(S(z)) agreeing with S on {S > 1/2}
  let b₀ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let denom : V (n + 1) → ℝ := fun z => S z + b₀ (S z)
  have hdenom_smooth : ContDiff ℝ ∞ denom := hS_smooth.add (b₀.contDiff.comp hS_smooth)
  have hdenom_pos : ∀ z, 0 < denom z := fun z => by
    by_cases hle : S z ≤ 1 / 4
    · have hb1 : b₀ (S z) = 1 := b₀.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (hS_nonneg z)]; exact hle)
      dsimp only [denom]; linarith [hS_nonneg z]
    · have hb0 : 0 ≤ b₀ (S z) := b₀.nonneg
      dsimp only [denom]; linarith
  -- Partition of unity η_x(z) = ψ_x(z) / denom(z)
  let η : closure Ω → V (n + 1) → ℝ := fun x z => ψ x z / denom z
  have hη_smooth : ∀ x, ContDiff ℝ ∞ (η x) := fun x =>
    (hψ_smooth x).div hdenom_smooth fun z => (hdenom_pos z).ne'
  have hη_sum_nbhd : ∀ z, 1 / 2 < S z → (∑ x ∈ I, η x z) = 1 := by
    intro z hz
    have hb0 : b₀ (S z) = 0 := b₀.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hS_nonneg z)]; exact hz.le)
    have hden : denom z = S z := by simp [denom, hb0]
    have hSne : S z ≠ 0 := by linarith
    simp only [η, hden, ← Finset.sum_div]
    exact div_self hSne
  have hη_sum_cl : ∀ z ∈ closure Ω, (∑ x ∈ I, η x z) = 1 := fun z hz =>
    hη_sum_nbhd z (by linarith [hS_ge_one z hz])
  -- Multiply F by η_x to get pieces G_x
  let G : closure Ω → Func (n + 1) := fun x z => (η x z : ℂ) * F z
  have hG_smooth : ∀ x, ContDiff ℝ ∞ (G x) := fun x =>
    (Complex.ofRealCLM.contDiff.comp (hη_smooth x)).mul hF
  have hG_tsupp : ∀ x, tsupport (G x) ⊆ ball x.1 (r x) := fun x => by
    refine (closure_minimal ?_ (isClosed_tsupport (ψ x))).trans (hψ_supp x)
    intro z hz
    by_contra hnot
    have hψ0 : ψ x z = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hz (by simp [G, η, hψ0])
  have hG_compact : ∀ x, HasCompactSupport (G x) := fun x =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x.1 (r x))
      ((subset_closure.trans (hG_tsupp x)).trans ball_subset_closedBall)
  -- On Ω, ∑ x ∈ I, partialAt j (G x) z = partialAt j F z
  have hsum_partial : ∀ z ∈ Ω, (∑ x ∈ I, partialAt j (G x) z) = partialAt j F z := by
    intro z hz
    have hU0 : IsOpen {w : V (n + 1) | 1 / 2 < S w} := isOpen_lt continuous_const hS_smooth.continuous
    have hzU0 : z ∈ {w : V (n + 1) | 1 / 2 < S w} := by
      change 1 / 2 < S z; linarith [hS_ge_one z (subset_closure hz)]
    have hev : (fun w => ∑ x ∈ I, G x w) =ᶠ[𝓝 z] F := by
      filter_upwards [hU0.mem_nhds hzU0] with w hw
      simp only [G, ← Finset.sum_mul]
      have h1 : (∑ x ∈ I, (η x w : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, hη_sum_nbhd w hw, Complex.ofReal_one]
      rw [h1, one_mul]
    have hd_sum : HasFDerivAt (fun w => ∑ x ∈ I, G x w) (∑ x ∈ I, fderiv ℝ (G x) z) z :=
      HasFDerivAt.fun_sum fun x _ => ((hG_smooth x).differentiable (by simp) z).hasFDerivAt
    have hd_F : HasFDerivAt (fun w => ∑ x ∈ I, G x w) (fderiv ℝ F z) z :=
      ((hF.differentiable (by simp) z).hasFDerivAt).congr_of_eventuallyEq hev
    have hsum_app : (∑ x ∈ I, fderiv ℝ (G x) z) (axis j) = ∑ x ∈ I, fderiv ℝ (G x) z (axis j) := by
      induction I using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp
    have heq := congrArg (fun L : V (n + 1) →L[ℝ] ℂ => L (axis j)) (hd_sum.unique hd_F)
    rw [hsum_app] at heq
    exact heq
  -- On frontier Ω, ∑ x ∈ I, G x y * normal = F y * normal
  have hsum_bd : ∀ y ∈ frontier Ω, (∑ x ∈ I, G x y * ((normal Ω y j : ℝ) : ℂ)) =
      F y * ((normal Ω y j : ℝ) : ℂ) := by
    intro y hy
    simp only [G, ← Finset.sum_mul]
    have h1 : (∑ x ∈ I, (η x y : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hη_sum_cl y (frontier_subset_closure hy), Complex.ofReal_one]
    rw [h1, one_mul]
  -- Sum the local divergence identities over x ∈ I
  have := Dirichlet.finite_dx hb
  have := area_finite hΩ
  have hint_bulk : ∀ x ∈ I, Integrable (partialAt j (G x)) (dx Ω) := fun x _ =>
    (bounded_memLp ho hb (smooth_partial (hG_smooth x) j).continuous).integrable (by norm_num)
  have hint_bd : ∀ x ∈ I, Integrable (fun y => G x y * ((normal Ω y j : ℝ) : ℂ)) (area Ω) := fun x _ =>
    (Boundary.test_mem hΩ j (hG_smooth x).continuous).integrable (by norm_num)
  calc
    (∫ z, partialAt j F z ∂dx Ω)
        = ∫ z, (∑ x ∈ I, partialAt j (G x) z) ∂dx Ω := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
          exact (hsum_partial z hz).symm
    _ = ∑ x ∈ I, ∫ z, partialAt j (G x) z ∂dx Ω := integral_finsetSum I hint_bulk
    _ = ∑ x ∈ I, ∫ y, G x y * ((normal Ω y j : ℝ) : ℂ) ∂area Ω :=
          Finset.sum_congr rfl fun x _ => hr_div x (G x) (hG_smooth x) (hG_compact x) (hG_tsupp x)
    _ = ∫ y, (∑ x ∈ I, G x y * ((normal Ω y j : ℝ) : ℂ)) ∂area Ω :=
          (integral_finsetSum I hint_bd).symm
    _ = ∫ y, F y * ((normal Ω y j : ℝ) : ℂ) ∂area Ω := by
          refine integral_congr_ae ?_
          filter_upwards [Boundary.wall_ae Ω] with y hy
          exact hsum_bd y hy

/-- Global Gauss divergence theorem on any `Domain Ω ⊆ V d`. -/
theorem divergence_theorem {Ω : Set (V d)} (hΩ : Domain Ω)
    {F : Func d} (hF : ContDiff ℝ ∞ F) (j : Fin d) :
    (∫ x, partialAt j F x ∂dx Ω) =
      ∫ y, F y * ((normal Ω y j : ℝ) : ℂ) ∂area Ω := by
  cases d with
  | zero => exfalso; have := hΩ.1; omega
  | succ n => exact divergence_theorem_succ hΩ hF j

/-- Every smooth function `f : Func d` defines an `H1 Ω` field with trace `f` on `frontier Ω`. -/
theorem smooth_H1 {Ω : Set (V d)} (hΩ : Domain Ω) {f : Func d} (hf : ContDiff ℝ ∞ f) :
    H1 Ω ⟨f, fun i => partialAt i f, f⟩ := by
  have ho := hΩ.2.2.1
  have hb := hΩ.2.2.2.1
  have := area_finite hΩ
  have htr_mem : MemLp f 2 (area Ω) := by
    obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine MemLp.of_bound hf.continuous.aestronglyMeasurable C ?_
    filter_upwards [Boundary.wall_ae Ω] with y hy
    exact hC y (frontier_subset_closure hy)
  refine ⟨bounded_memLp ho hb hf.continuous, htr_mem, fun i => ?_⟩
  refine ⟨bounded_memLp ho hb (smooth_partial hf i).continuous, fun φ hφ => ?_⟩
  have hprod : ContDiff ℝ ∞ (fun x => f x * φ x) := hf.mul hφ
  have hdiv := divergence_theorem hΩ hprod i
  refine Eq.trans ?_ hdiv
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hu := (hf.differentiable (by simp) x).hasFDerivAt
  have hv := (hφ.differentiable (by simp) x).hasFDerivAt
  change partialAt i f x * φ x + f x * fderiv ℝ φ x (axis i) = fderiv ℝ (f * φ) x (axis i)
  rw [(hu.mul hv).fderiv]
  change partialAt i f x * φ x + f x * partialAt i φ x =
    f x * partialAt i φ x + φ x * partialAt i f x
  ring

/-- Exact Green identity for smooth Neumann trial functions. -/
theorem green_mode_neumann {Ω : Set (V d)} {S : Spectrum d} (hΩ : Domain Ω)
    (hS : BasisFor Ω (Wall.neumann.D Ω) 0 S)
    {f : Func d} (hf : ContDiff ℝ ∞ f) (hbc : WallBC Ω .neumann f) (j : ℕ) :
    pair Ω (fun x => -lap f x) (S.φ j).f = (S.μ j : ℂ) * pair Ω f (S.φ j).f :=
  green_mode_of_H1 hΩ hS hf hbc (smooth_H1 hΩ hf) j

/-- Unified exact Green identity for smooth Dirichlet or Neumann trial functions. -/
theorem green_mode_wall {Ω : Set (V d)} {S : Spectrum d} (hΩ : Domain Ω) {w : Wall}
    (hS : BasisFor Ω (w.D Ω) 0 S)
    {f : Func d} (hf : ContDiff ℝ ∞ f) (hbc : WallBC Ω w f) (j : ℕ) :
    pair Ω (fun x => -lap f x) (S.φ j).f = (S.μ j : ℂ) * pair Ω f (S.φ j).f := by
  cases w
  · exact green_mode_dirichlet hΩ hS hf hbc j
  · exact green_mode_neumann hΩ hS hf hbc j

theorem smooth_lap {f : Func d} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) := by
  have heq : lap f = fun x => ∑ i : Fin d, partialAt i (partialAt i f) x :=
    funext (lap_eq_sum_partialAt hf)
  rw [heq]
  exact ContDiff.sum fun i _ => smooth_partial (smooth_partial hf i) i

/-- Unified exact eigenbasis Duhamel `L²` inequality for BOTH Dirichlet and Neumann walls. -/
theorem duhamel_L2_wall {Ω : Set (V d)} {S : Spectrum d} (hΩ : Domain Ω) {w : Wall}
    (hS : BasisFor Ω (w.D Ω) 0 S)
    {h T M : ℝ} (hh : 0 < h) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (u ut : ℝ → Func d)
    (hu_smooth : ∀ s ∈ Icc 0 T, ContDiff ℝ ∞ (u s))
    (hu_bc : ∀ s ∈ Icc 0 T, WallBC Ω w (u s))
    (hut_mem : ∀ s ∈ Icc 0 T, MemLp (ut s) 2 (dx Ω))
    (hpair_deriv : ∀ j : ℕ, ∀ s ∈ Icc 0 T,
      HasDerivAt (fun r => pair Ω (u r) (S.φ j).f) (pair Ω (ut s) (S.φ j).f) s)
    (hres_cont : ∀ j : ℕ, ContinuousOn
      (fun s => pair Ω (fun x => Complex.I * (h : ℂ) * ut s x + ((h : ℂ) ^ 2) * lap (u s) x) (S.φ j).f)
      (Icc 0 T))
    (hres_bound : ∀ s (hs : s ∈ Icc 0 T),
      ‖((hut_mem s hs).const_mul (Complex.I * (h : ℂ)) |>.add
        ((bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_lap (hu_smooth s hs)).continuous).const_mul ((h : ℂ) ^ 2))).toLp _‖ ≤ M) :
    ‖(bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (hu_smooth T ⟨hT, le_rfl⟩).continuous).toLp (u T) -
      unitary h hS T ((bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (hu_smooth 0 ⟨le_rfl, hT⟩).continuous).toLp (u 0))‖ ≤
      (T / h) * M := by
  have hu_mem : ∀ s ∈ Icc 0 T, MemLp (u s) 2 (dx Ω) := fun s hs =>
    bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (hu_smooth s hs).continuous
  have hlap_mem : ∀ s ∈ Icc 0 T, MemLp (lap (u s)) 2 (dx Ω) := fun s hs =>
    bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_lap (hu_smooth s hs)).continuous
  exact duhamel_L2 hS hh hT hM u ut hu_mem hut_mem hlap_mem
    hpair_deriv
    (fun j s hs => green_mode_wall hΩ hS (hu_smooth s hs) (hu_bc s hs) j)
    hres_cont hres_bound

end GaussDiv
end Weyl
