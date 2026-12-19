module

public import TwoTermWeylLawLean.ShortTimeWiring.LocalKernels
public import TwoTermWeylLawLean.DirichletFourier
public import TwoTermWeylLawLean.LoopReduction
public import TwoTermWeylLawLean.Lift

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate Classical Pointwise

namespace Weyl.SystemDerivations
open Weyl.Dyn Dirichlet Window

variable {d : ℕ} {Ω D : Set (V d)}

/-! ## Section 1: Qualifying Points, Antipodal Invariance & Finite-Time Non-Looping -/

/-- Antipodal map `v ↦ -v` on the unit sphere `Dir d`. -/
def negDir (v : Dir d) : Dir d :=
  ⟨-v.val, by simp⟩

lemma negDir_involutive (v : Dir d) : negDir (negDir v) = v := by
  ext; simp [negDir]

lemma negDir_continuous : Continuous (negDir (d := d)) :=
  (continuous_neg.comp continuous_subtypeVal).subtype_mk _

lemma negDir_measurable : Measurable (negDir (d := d)) :=
  negDir_continuous.measurable

/-- Antipodal invariance of the spherical measure `directions d = volume.toSphere`:
for every set `S ⊆ Dir d`, `directions d (negDir ⁻¹' S) = directions d S`. -/
theorem directions_preimage_negDir (S : Set (Dir d)) :
    directions d (negDir ⁻¹' S) = directions d S := by
  have hmeas_pres : MeasurePreserving (negDir (d := d)) (directions d) (directions d) := by
    refine ⟨negDir_measurable, ?_⟩
    refine Measure.ext fun T hT => ?_
    rw [Measure.map_apply negDir_measurable hT]
    unfold directions
    rw [Measure.toSphere_apply' (volume : Measure (V d)) hT,
      Measure.toSphere_apply' (volume : Measure (V d)) (negDir_measurable hT)]
    congr 1
    have hcone : (Ioo (0 : ℝ) 1 • (Subtype.val '' (negDir ⁻¹' T) : Set (V d))) =
        -(Ioo (0 : ℝ) 1 • (Subtype.val '' T : Set (V d))) := by
      ext y
      simp only [Set.mem_smul, Set.mem_neg, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨r, hr, (-v.val), ⟨negDir v, hv, rfl⟩, ?_⟩
        simp [smul_neg]
      · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, hy⟩
        refine ⟨r, hr, (-v.val), ⟨negDir v, ?_, rfl⟩, ?_⟩
        · simpa [negDir_involutive] using hv
        · rw [smul_neg, hy, neg_neg]
    rw [hcone, Measure.measure_neg]
  have heq_map : Measure.map negDir (directions d) = directions d := hmeas_pres.map_eq
  -- Extend from measurable sets to arbitrary sets via `toMeasurable`
  have hle : ∀ A : Set (Dir d), directions d (negDir ⁻¹' A) ≤ directions d A := fun A => by
    let M := toMeasurable (directions d) A
    have hM : MeasurableSet M := measurableSet_toMeasurable _ _
    have hsub : negDir ⁻¹' A ⊆ negDir ⁻¹' M := preimage_mono (subset_toMeasurable _ _)
    calc directions d (negDir ⁻¹' A)
        ≤ directions d (negDir ⁻¹' M) := measure_mono hsub
      _ = Measure.map negDir (directions d) M := (Measure.map_apply negDir_measurable hM).symm
      _ = directions d M := by rw [heq_map]
      _ = directions d A := measure_toMeasurable A
  refine le_antisymm (hle S) ?_
  have hinv : negDir ⁻¹' (negDir ⁻¹' S) = S := by
    ext v; simp [negDir_involutive]
  simpa [hinv] using hle (negDir ⁻¹' S)

/-- **Qualifying Interior Point (`main.tex:448–450`)**:
`x ∈ Ω` and almost every unit direction `v ∈ Dir d` has a two-sided regular billiard trajectory
from `(x, v)` without spatial returns to `x`. -/
def QualifyingPoint {d : ℕ} (Ω : Set (V d)) (x : V d) : Prop :=
  x ∈ Ω ∧
  directions d {v : Dir d | ¬ ∃ o, Regular Ω (x, v) o} = 0 ∧
  directions d {v : Dir d | Returns Ω (x, v) false} = 0

/-- **Internal proof from `TheoremA`**: almost every `x ∈ Ω` is a `QualifyingPoint Ω x`. -/
theorem ae_qualifyingPoint_of_A (hA : TheoremA) (hΩ : Domain Ω) :
    ∀ᵐ x ∂dx Ω, QualifyingPoint Ω x := by
  have : IsFiniteMeasure (dx Ω) := finite_dx hΩ.2.2.2.1
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  have hloops := (loops_of_A hA hΩ).2
  have hsing_null : liouville Ω (singular Ω) = 0 := (theoremA_iff.mp hA d Ω hΩ).1
  let E : Set (State d) := toMeasurable (liouville Ω) (singular Ω)
  have hE_meas : MeasurableSet E := measurableSet_toMeasurable _ _
  have hE_null : liouville Ω E = 0 := by rw [measure_toMeasurable]; exact hsing_null
  have hae_E : ∀ᵐ z ∂liouville Ω, z ∉ E := by
    rw [ae_iff]; simpa using hE_null
  have hae_prod : ∀ᵐ x ∂dx Ω, ∀ᵐ v ∂directions d, (x, v) ∉ E :=
    (Measure.ae_prod_iff_ae_ae hE_meas.compl).mp hae_E
  filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet, hae_prod, hloops] with x hx hreg_x hret_x
  refine ⟨hx, ?_, hret_x⟩
  have hsub : {v : Dir d | ¬ ∃ o, Regular Ω (x, v) o} ⊆ {v : Dir d | (x, v) ∈ E} := fun v hv =>
    subset_toMeasurable (liouville Ω) (singular Ω) ⟨hx, hv⟩
  refine measure_mono_null hsub ?_
  rw [ae_iff] at hreg_x
  simpa using hreg_x

/-- Finite-time geometric non-looping from a single state `z = (x, v)` up to arclength `T`:
`z` has a two-sided regular trajectory `o` that never returns to `z.1` during `(0, T]`. -/
def NoSpatialReturnUpTo {d : ℕ} (Ω : Set (V d)) (z : State d) (T : ℝ) : Prop :=
  ∃ o, Regular Ω z o ∧ ∀ q : ℕ, ∀ s : ℝ, 0 < s → s ≤ T → o.t q ≤ s → s < o.t (q + 1) →
    o.atFlight q s ≠ z.1

/-- **Finite-Time Compact Non-Looping Direction Family (`main.tex:3651–3655`)**:
`B ⊆ Dir d` is compact and for every `v ∈ B`, BOTH forward (`v`) and backward (`-v`)
billiard orbits from `x` are regular and avoid `x` up to arclength `5 * T`. -/
def NonLoopingAt {d : ℕ} (Ω : Set (V d)) (x : V d) (B : Set (Dir d)) (T : ℝ) : Prop :=
  IsCompact B ∧ ∀ v ∈ B,
    NoSpatialReturnUpTo Ω (x, v) (5 * T) ∧ NoSpatialReturnUpTo Ω (x, negDir v) (5 * T)

private lemma noSpatialReturnUpTo_of_regular_not_returns (hΩ : Domain Ω) {z : State d} {T : ℝ}
    (hreg : ∃ o, Regular Ω z o) (hnot : ¬ Returns Ω z false) :
    NoSpatialReturnUpTo Ω z T := by
  obtain ⟨o, ho⟩ := hreg
  refine ⟨o, ho, fun q s hs _ hlo hhi heq => ?_⟩
  rcases hlo.eq_or_lt with rfl | hlt
  · -- At `s = o.t q`, `o.atFlight q (o.t q) = o.y q ∈ frontier Ω`, impossible since `z.1 ∈ Ω` and `Ω` open!
    have hhit : o.atFlight q (o.t q) = o.y q := by unfold Orbit.atFlight; simp
    rw [hhit] at heq
    have hfr : o.y q ∈ frontier Ω := ho.hit q
    rw [heq] at hfr
    exact hfr.2 (hΩ.2.2.1.interior_eq.symm ▸ ho.1)
  · -- On the open flight `o.t q < s < o.t (q + 1)`, `o.curve Ω s = (o.atFlight q s, o.u q)`!
    apply hnot
    refine ⟨univ, o.curve Ω, ho.generalized hΩ, s, mem_univ s, hs, ?_, fun h => Bool.noConfusion h⟩
    have hopen : s ∈ Ioo (o.t (q : ℤ)) (o.t ((q : ℤ) + 1)) := ⟨hlt, hhi⟩
    rw [ho.curve_open hopen]
    exact heq

/-- **Internal Radon Inner-Regularity Selection (`main.tex:3651–3655`)**:
At EVERY `QualifyingPoint Ω x`, for EVERY horizon `T > 0` and EVERY angular tolerance `η > 0`,
there exists a compact direction set `B ⊆ Dir d` satisfying `NonLoopingAt Ω x B T` with
`(directions d).real Bᶜ < η`. -/
theorem exists_nonLooping_compact_of_qualifying (hΩ : Domain Ω) {x : V d}
    (hx : QualifyingPoint Ω x) {T η : ℝ} (hη : 0 < η) :
    ∃ B : Set (Dir d), NonLoopingAt Ω x B T ∧ (directions d).real Bᶜ < η := by
  have hfin : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  let Bad₁ : Set (Dir d) := {v | ¬ ∃ o, Regular Ω (x, v) o}
  let Bad₂ : Set (Dir d) := {v | ¬ ∃ o, Regular Ω (x, negDir v) o}
  let Bad₃ : Set (Dir d) := {v | Returns Ω (x, v) false}
  let Bad₄ : Set (Dir d) := {v | Returns Ω (x, negDir v) false}
  have hB1 : directions d Bad₁ = 0 := hx.2.1
  have hB2 : directions d Bad₂ = 0 := by
    have : Bad₂ = negDir ⁻¹' Bad₁ := rfl
    rw [this, directions_preimage_negDir, hB1]
  have hB3 : directions d Bad₃ = 0 := hx.2.2
  have hB4 : directions d Bad₄ = 0 := by
    have : Bad₄ = negDir ⁻¹' Bad₃ := rfl
    rw [this, directions_preimage_negDir, hB3]
  let Bad : Set (Dir d) := Bad₁ ∪ Bad₂ ∪ Bad₃ ∪ Bad₄
  have hBad_null : directions d Bad = 0 :=
    measure_union_null (measure_union_null (measure_union_null hB1 hB2) hB3) hB4
  let M : Set (Dir d) := toMeasurable (directions d) Bad
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM_null : directions d M = 0 := by rw [measure_toMeasurable]; exact hBad_null
  let G : Set (Dir d) := Mᶜ
  have hG_meas : MeasurableSet G := hM_meas.compl
  have hG_ne_top : directions d G ≠ ⊤ := measure_ne_top _ _
  have hη_pos : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη
  obtain ⟨B, hB_sub, hB_comp, hdiff_lt⟩ :=
    hG_meas.exists_isCompact_sdiff_lt hG_ne_top hη_pos.ne'
  refine ⟨B, ⟨hB_comp, fun v hv => ?_⟩, ?_⟩
  · have hvG : v ∈ G := hB_sub hv
    have hvNotBad : v ∉ Bad := fun h => hvG (subset_toMeasurable _ _ h)
    have h1 : ∃ o, Regular Ω (x, v) o := by
      by_contra h; exact hvNotBad (Or.inl (Or.inl (Or.inl h)))
    have h2 : ∃ o, Regular Ω (x, negDir v) o := by
      by_contra h; exact hvNotBad (Or.inl (Or.inl (Or.inr h)))
    have h3 : ¬ Returns Ω (x, v) false := fun h => hvNotBad (Or.inl (Or.inr h))
    have h4 : ¬ Returns Ω (x, negDir v) false := fun h => hvNotBad (Or.inr h)
    exact ⟨noSpatialReturnUpTo_of_regular_not_returns hΩ h1 h3,
      noSpatialReturnUpTo_of_regular_not_returns hΩ h2 h4⟩
  · have hBc_sub : Bᶜ ⊆ (G \ B) ∪ M := fun v hv => by
      by_cases hvM : v ∈ M
      · exact Or.inr hvM
      · exact Or.inl ⟨hvM, hv⟩
    have hBc_lt : directions d Bᶜ < ENNReal.ofReal η := by
      calc directions d Bᶜ ≤ directions d ((G \ B) ∪ M) := measure_mono hBc_sub
        _ ≤ directions d (G \ B) + directions d M := measure_union_le _ _
        _ = directions d (G \ B) := by rw [hM_null, add_zero]
        _ < ENNReal.ofReal η := hdiff_lt
    rw [measureReal_def]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hBc_lt |>.trans_eq
      (ENNReal.toReal_ofReal hη.le)

def JointLocalLimit {d : ℕ} (S : Spectrum d) (c : Cut) (x : V d) : Prop :=
  Tendsto (fun p : ℝ × V d => |diagonal S c p.1 p.2 - a d * p.1 ^ d| / p.1 ^ (d - 1))
    (atTop ×ˢ 𝓝 x) (𝓝 0)

/-- Specializing `JointLocalLimit` to `y = x` immediately yields `LocalLaw S c x`. -/
theorem localLaw_of_jointLocalLimit {S : Spectrum d} {c : Cut} {x : V d}
    (h : JointLocalLimit S c x) : LocalLaw S c x := by
  let F : ℝ × V d → ℝ := fun p => |diagonal S c p.1 p.2 - a d * p.1 ^ d| / p.1 ^ (d - 1)
  have h1 : Tendsto (F ∘ fun t : ℝ => (t, x)) atTop (𝓝 0) :=
    Filter.Tendsto.comp (f := fun t : ℝ => (t, x)) (g := F) h (tendsto_id.prodMk tendsto_const_nhds)
  unfold LocalLaw
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp h1) ε hε, eventually_gt_atTop (0 : ℝ)] with t ht htp
  change dist (|diagonal S c t x - a d * t ^ d| / t ^ (d - 1)) 0 < ε at ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (pow_nonneg htp.le _))] at ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg htp.le _)]
  exact ((div_lt_iff₀ (pow_pos htp _)).mp ht).le

structure LocalWaveAt (Ω : Set (V d)) (spectrum : Spectrum d) (location : V d) : Prop where
  windows : ∃ short bound : ℝ, 0 < short ∧ 0 < bound ∧
    ∀ horizon : ℝ, 1 ≤ horizon → ∀ good : Set (Dir d), NonLoopingAt Ω location good horizon →
      ∀ tolerance : ℝ, (directions d).real goodᶜ < tolerance →
      ∃ (aperture : Aperture d) (error : ℝ), 0 < error ∧
        (∀ direction ∈ good, ∀ radius ∈ Icc (1 / 2 : ℝ) (3 / 2),
          aperture.symbol (radius • direction.val) = 1) ∧
        ∀ᶠ pair in atTop ×ˢ 𝓝 location,
          let t := pair.1
          let center := pair.2
          let total := point spectrum center
          let main := aperture.source Ω spectrum center t
          let band := weights d spectrum.μ t
          Metric.ball center aperture.radius ⊆ Ω ∧
          ∃ indices, Covers spectrum.μ t indices ∧
            |timePrimitive spectrum.μ t indices (band total) short - a d * t| ≤ error / t ∧
            |timeChange spectrum.μ t indices (band main) horizon short| ≤ error / t ∧
            Density spectrum.μ t indices (band main) horizon (bound / horizon) ∧
            Density spectrum.μ t indices (band (total - main)) short (bound * tolerance) ∧
            Density spectrum.μ t indices (band (total + main)) short bound

def LocalWaveParametrix : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ D, Partition Ω D →
    ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ → ∀ spectrum, BasisFor Ω D σ spectrum →
      ∀ location ∈ Ω, LocalWaveAt Ω spectrum location

def angularLeak (aperture : Aperture d) : ℝ := (directions d).real
  {direction | ∃ radius ∈ Icc (1 / 2 : ℝ) (3 / 2), aperture.symbol (radius • direction.val) ≠ 1}

def InteriorKernels : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ D, Partition Ω D →
  ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ → ∀ spectrum, BasisFor Ω D σ spectrum →
  ∀ location ∈ Ω, ∃ short bound : ℝ, 0 < short ∧ 0 < bound ∧
    ∀ horizon : ℝ, 1 ≤ horizon → ∀ good : Set (Dir d), NonLoopingAt Ω location good horizon →
    ∃ (aperture : Aperture d) (error : ℝ), 0 < error ∧
      (∀ direction ∈ good, ∀ radius ∈ Icc (1 / 2 : ℝ) (3 / 2),
        aperture.symbol (radius • direction.val) = 1) ∧
      ∀ᶠ pair in atTop ×ˢ 𝓝 location,
        let freq := pair.1
        let center := pair.2
        let total := point spectrum center
        let main := aperture.source Ω spectrum center freq
        let band := weights d spectrum.μ freq
        Metric.ball center aperture.radius ⊆ Ω ∧
        ∃ indices, Covers spectrum.μ freq indices ∧
          ShortExpansion d spectrum.μ freq indices (band total) short (a d) 0 (error / freq) ∧
          TimeCancellation spectrum.μ freq indices (band main) horizon short (error / freq) ∧
          ResolventBand spectrum.μ freq indices (band main) horizon (bound / horizon) ∧
          ResolventBand spectrum.μ freq indices (band (total - main)) short
            (bound * (angularLeak aperture + error / freq)) ∧
          ResolventBand spectrum.μ freq indices (band (total + main)) short bound

theorem windows_of_interior (kernels : InteriorKernels) : LocalWaveParametrix := by
  intro d Ω domain D partition σ smooth spectrum basis location inside
  obtain ⟨short, bound, hs, hb, waves⟩ := kernels d Ω domain D partition σ smooth spectrum basis
    location inside
  refine ⟨short, bound, hs, hb, ?_⟩
  intro horizon large good safe tolerance small
  obtain ⟨aperture, error, he, agree, data⟩ := waves horizon large good safe
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  have leak : angularLeak aperture ≤ (directions d).real goodᶜ := by
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro direction ⟨radius, member, miss⟩ included
    exact miss (agree direction included radius member)
  have decay : Tendsto (fun freq : ℝ => error / freq) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have high := decay.eventually_lt_const (sub_pos.mpr (leak.trans_lt small))
  refine ⟨aperture, error, he, agree, ?_⟩
  filter_upwards [data, tendsto_fst.eventually high, tendsto_fst.eventually
    (eventually_gt_atTop (0 : ℝ))] with pair raw limit positive
  obtain ⟨ball, indices, cover, expansion, cancellation, main, minus, plus⟩ := raw
  refine ⟨ball, indices, cover, ?_, cancellation.change, main.density, ?_, plus.density⟩
  · simpa only [add_zero] using expansion.anchor positive
  · change error / pair.1 < tolerance - angularLeak aperture at limit
    have budget : bound * (angularLeak aperture + error / pair.1) ≤ bound * tolerance :=
      mul_le_mul_of_nonneg_left (by linarith only [limit]) hb.le
    exact (minus.enlarge budget).density

theorem LocalWaveAt.joint {spectrum : Spectrum d} {location : V d} (hΩ : Domain Ω)
    (waves : LocalWaveAt Ω spectrum location) (cut : Cut) (hx : QualifyingPoint Ω location) :
    JointLocalLimit spectrum cut location := by
  obtain ⟨constant, hc, transfer⟩ := transfer_exists
  obtain ⟨short, bound, hs, hb, windows⟩ := waves.windows
  rw [JointLocalLimit, Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (8 * constant * bound)
  have hd : 0 < δ := by unfold δ; positivity
  let horizon := max 1 δ⁻¹
  have hh : 1 ≤ horizon := le_max_left _ _
  have hp : 0 < horizon := zero_lt_one.trans_le hh
  obtain ⟨good, hgood, hsize⟩ := exists_nonLooping_compact_of_qualifying
    (T := horizon) hΩ hx (sq_pos_of_pos hd)
  obtain ⟨aperture, error, he, _, data⟩ := windows horizon hh good hgood _ hsize
  have large : ∀ᶠ pair : ℝ × V d in atTop ×ˢ 𝓝 location, 8 * error / ε < pair.1 :=
    tendsto_fst.eventually (eventually_gt_atTop _)
  filter_upwards [large, data] with pair ht raw
  have ht' : 0 < pair.1 := lt_trans (by positivity) ht
  obtain ⟨_, indices, cover, base, change, main, minus, plus⟩ := raw
  rw [timePrimitive_eq hs] at base
  rw [timeChange_eq hp hs] at change
  have mixed := transfer.mixed hc ht' minus plus cut
  have single := transfer.single ht' main cut
  have hsmall : error / pair.1 < ε / 8 := by
    rw [div_lt_iff₀ ht']; linarith [(div_lt_iff₀ hε).mp ht]
  have hcancel : constant * (bound * δ) = ε / 8 := by unfold δ; field_simp
  have hlong : constant * (bound / horizon) ≤ ε / 8 := by
    rw [← hcancel, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (inv_le_comm₀ hp hd |>.mpr (le_max_right _ _)) hb.le) hc.le
  rw [show bound * δ ^ 2 * bound = (bound * δ) ^ 2 by ring,
    Real.sqrt_sq (by positivity), hcancel] at mixed
  let mainSource := aperture.source Ω spectrum pair.2 pair.1
  have hmain : |jump d spectrum.μ pair.1 indices mainSource cut short| ≤
      ε / 8 + error / pair.1 :=
    (abs_sub_le _ (primitive d spectrum.μ pair.1 indices mainSource horizon) _).trans
      (add_le_add (single.trans hlong) change)
  have triangle (first second : ℝ) : |first| ≤ |first - second| + |second| := by
    simpa only [sub_zero] using abs_sub_le first second 0
  have hjump := (triangle _ _).trans (add_le_add mixed hmain)
  have hfinal := (point_bound hΩ.1 ht' cover cut pair.2 short).trans (add_le_add hjump base)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (pow_nonneg ht'.le _))]
  exact hfinal.trans_lt (by linarith)

theorem jointLocalLimit_of_qualifying (hΩ : Domain Ω) (hD : Partition Ω D)
    {σ : V d → ℝ} (hσ : ContDiff ℝ ∞ σ) {S : Spectrum d} (hS : BasisFor Ω D σ S)
    (hloc : LocalWaveParametrix) (c : Cut) {x : V d} (hx : QualifyingPoint Ω x) :
    JointLocalLimit S c x :=
  (hloc d Ω hΩ D hD σ hσ S hS x hx.1).joint hΩ c hx

end Weyl.SystemDerivations
