module
public import TwoTermWeylLawLean.ShortTimeWiring.ComponentPackets
public import TwoTermWeylLawLean.SystemDerivations.BoundaryPerturbation
public import TwoTermWeylLawLean.R7Polarizations

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Classical ContDiff Topology ENNReal RealInnerProductSpace

namespace Weyl.SystemDerivations
open Window

variable {d degree : ℕ} {Ω : Set (V d)} {wall : Wall}

structure PositiveFrame (Ω : Set (V d)) (degree : ℕ) (wall : Wall) (co : Bool) where
  μ : ℕ → ℝ
  forms : ℕ → Form d degree
  positive : ∀ index, 0 < μ index
  discrete : Tendsto μ atTop atTop
  eigen : ∀ index, hodgeMode Ω wall co (μ index) (forms index)
  orth : ∀ left right, formPair Ω (forms left) (forms right) = if left = right then 1 else 0
  parseval : ∀ (value : ℝ) (field : Form d degree), 0 < value →
    hodgeMode Ω wall co value field → formPair Ω field field = 1 →
    ∑ᶠ index, (if μ index = value then ‖formPair Ω field (forms index)‖ ^ 2 else 0) = 1
  bessel : ∀ {size : ℕ} (fields : Fin size → Form d degree),
    (∀ slot vectors, ContDiff ℝ ∞ (component (fields slot) vectors)) →
    (∀ left right, formPair Ω (fields left) (fields right) = if left = right then 1 else 0) →
    ∀ index, (∑ slot, ‖formPair Ω (fields slot) (forms index)‖ ^ 2) ≤ 1

theorem finite_levels {values : ℕ → ℝ} (escape : Tendsto values atTop atTop) (cut : Cut) (energy : ℝ) :
    {index | cut.test (values index) energy}.Finite := by
  obtain ⟨limit, high⟩ := eventually_atTop.mp (escape.eventually (eventually_gt_atTop energy))
  refine (Set.finite_lt_nat limit).subset fun index hi => ?_
  change index < limit
  apply lt_of_not_ge
  intro large
  cases cut
  · exact (high index large).not_ge hi
  · exact (high index large).not_ge (le_of_lt hi)

theorem PositiveFrame.dimensions {co : Bool} (frame : PositiveFrame Ω degree wall co) (cut : Cut) (energy : ℝ) :
    IsGreatest (modeDims (hodgeMode (p := degree) Ω wall co) (formPair Ω) cut energy)
      {index | cut.test (frame.μ index) energy}.ncard := by
  have finite := finite_levels frame.discrete cut energy
  rw [Set.ncard_eq_toFinset_card _ finite]
  let indices := finite.toFinset
  constructor
  · let coord := indices.equivFin.symm
    refine ⟨fun slot => frame.forms (coord slot), fun slot => frame.μ (coord slot),
      fun slot => ⟨frame.positive _, finite.mem_toFinset.mp (coord slot).property, frame.eigen _⟩, ?_⟩
    intro left right
    simp only [frame.orth, Subtype.val_inj, coord.injective.eq_iff]
  rintro size ⟨fields, values, admissible, orth⟩
  let coeff := fun slot index => if frame.μ index = values slot then
    ‖formPair Ω (fields slot) (frame.forms index)‖ ^ 2 else 0
  have total (slot) : (∑ index ∈ indices, coeff slot index) = 1 := by
    have full := frame.parseval _ _ (admissible slot).1 (admissible slot).2.2 (by simp [orth])
    refine (finsum_eq_sum_of_support_subset (coeff slot) (s := indices) ?_).symm.trans full
    rw [Function.support_subset_iff']
    intro index outside
    refine ite_eq_right ?_
    intro eq
    exact outside (finite.mem_toFinset.mpr (show cut.test (frame.μ index) energy by
      rw [eq]; exact (admissible slot).2.1))
  have estimate : (size : ℝ) ≤ indices.card := by
    calc
      (size : ℝ) = ∑ slot, ∑ index ∈ indices, coeff slot index := by simp [total]
      _ = ∑ index ∈ indices, ∑ slot, coeff slot index := Finset.sum_comm
      _ ≤ ∑ _index ∈ indices, (1 : ℝ) := by
        refine Finset.sum_le_sum fun index _ => le_trans ?_
          (frame.bessel fields (fun slot => (admissible slot).2.2.1) orth index)
        apply Finset.sum_le_sum
        intro slot _
        unfold coeff
        split
        · exact le_rfl
        · exact sq_nonneg _
      _ = _ := by simp
  exact_mod_cast estimate

abbrev AxisLabel (d : ℕ) := Option (Fin (d - 1))

def slots (d degree : ℕ) :=
  (insert none (Finset.univ.image (some : Fin (d - 1) → AxisLabel d))).powersetCard degree

def polarity (wall : Wall) (slot : Finset (AxisLabel d)) : ℝ :=
  if none ∈ slot then -wall.sign else wall.sign

theorem slots_card (hd : 2 ≤ d) : (slots d degree).card = Nat.choose d degree := by
  have hinj : Function.Injective (some : Fin (d - 1) → AxisLabel d) := fun _ _ => Option.some.inj
  unfold slots
  rw [Finset.card_powersetCard, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    Nat.sub_add_cancel (by omega)]

structure Patch (Ω : Set (V d)) (degree : ℕ) where
  cutoff : V d → ℝ
  smooth : ContDiff ℝ ∞ cutoff
  axes : V d → AxisLabel d → V d
  orth : ∀ location ∈ tsupport cutoff, Orthonormal ℝ (axes location)
  adapted : ∀ location ∈ frontier Ω ∩ tsupport cutoff, axes location none = normal Ω location
  regular : ∀ location ∈ tsupport cutoff, ∀ label, ContDiffAt ℝ ∞ (fun pos => axes pos label) location
  order : Finset (AxisLabel d) → Fin degree → AxisLabel d
  labels : ∀ slot ∈ slots d degree, Function.Injective (order slot) ∧ range (order slot) = slot

def Patch.field (patch : Patch Ω degree) (slot : Finset (AxisLabel d))
    (form : Form d degree) : Func d := fun location =>
  patch.cutoff location * form location (patch.axes location ∘ patch.order slot)

def Patch.volumeMass (patch : Patch Ω degree) := ∫ loc, patch.cutoff loc ^ 2 ∂dx Ω

def Patch.wallMass (patch : Patch Ω degree) := ∫ loc, patch.cutoff loc ^ 2 ∂area Ω

structure CollarAtlas (Ω : Set (V d)) (degree : ℕ) where
  size : ℕ
  chart : Fin size → Patch Ω degree
  bulk : ∑ label, (chart label).volumeMass = vol Ω
  boundary : ∑ label, (chart label).wallMass = surf Ω
  resolution : ∀ form : Form d degree, (∀ vectors, ContDiff ℝ ∞ (component form vectors)) →
    (∑ label, ∑ slot ∈ slots d degree, mass Ω ((chart label).field slot form)) =
      (formPair Ω form form).re

def ScalarCollarWaves (Ω : Set (V d)) : Prop :=
  ∀ degree ≤ d, ∀ wall : Wall, ∃ (frame : PositiveFrame Ω degree wall false) (atlas : CollarAtlas Ω degree),
    ∀ label, ∀ slot ∈ slots d degree, ∀ β : ℝ, 0 < β → β < 1 / 2 →
      let patch := atlas.chart label
      let field := fun index => patch.field slot (frame.forms index)
      ComponentWaves Ω frame.μ (fun index => mass Ω (field index))
        (fun t state => damp d frame.μ (fun index => componentPacket Ω t (field index) state) t)
        (a d * patch.volumeMass) (polarity wall slot * b d * patch.wallMass) β

theorem dynamic_sum {ι : Type} {β : ℝ} (indices : Finset ι) (errors : ι → ℝ → ℝ)
    (bounds : ∀ index ∈ indices, InfimumBound d (errors index) (dynamicCost Ω β)) :
    InfimumBound d (fun t => ∑ index ∈ indices, errors index t) (dynamicCost Ω β) := by
  induction indices using Finset.induction_on with
  | empty =>
    refine ⟨1, zero_lt_one, Eventually.of_forall fun t => ?_⟩
    simp only [normalized, Finset.sum_empty, abs_zero, zero_div, one_mul]
    exact ShortTime.dynamicInf_nonneg Ω β t
  | @insert index rest hi ih =>
    simp only [Finset.sum_insert hi]
    exact infimumBound_add (bounds _ (Finset.mem_insert_self _ _))
      (ih fun other ho => bounds other (Finset.mem_insert_of_mem ho))

theorem trace_sum {ι : Type} (indices : Finset ι) (weight : ι → ℕ → ℝ) {μ : ℕ → ℝ}
    (discrete : Tendsto μ atTop atTop) (cut : Cut) (t : ℝ) :
    (∑ index ∈ indices, traceAt μ (weight index) cut t) =
      traceAt μ (fun mode => ∑ index ∈ indices, weight index mode) cut t := by
  obtain ⟨limit, high⟩ := eventually_atTop.mp (discrete.eventually (eventually_gt_atTop (t ^ 2)))
  have finite (fn : ℕ → ℝ) : traceAt μ fn cut t =
      ∑ mode ∈ Finset.range limit, if cut.test (μ mode) (t ^ 2) then fn mode else 0 := by
    apply finsum_eq_sum_of_support_subset
    rw [Function.support_subset_iff']
    intro mode outside
    have he := high mode (le_of_not_gt (fun h => outside (Finset.mem_range.mpr h)))
    cases cut <;> simp [Cut.test, he.not_ge, he.le.not_gt]
  simp_rw [finite]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro mode _
  split <;> simp [*]

theorem hodgeCount_of_collar (domain : Domain Ω) (waves : ScalarCollarWaves Ω)
    {β : ℝ} (hβ : 0 < β) (upper : β < 1 / 2) (degree : ℕ) (hd : degree ≤ d)
    (wall : Wall) (cut : Cut) :
    (∀ energy, BddAbove (modeDims (hodgeMode (p := degree) Ω wall false) (formPair Ω) cut energy)) ∧
    InfimumBound d (remainder Ω
      (FullSpec.positiveCount (hodgeMode (p := degree) Ω wall false) (formPair Ω) cut 1)
      (Nat.choose d degree * a d) (wall.sign * diffChoose (d - 1) degree * b d))
      (dynamicCost Ω β) := by
  obtain ⟨frame, atlas, localWaves⟩ := waves degree hd wall
  refine ⟨fun energy => (frame.dimensions cut energy).bddAbove, ?_⟩
  let weight := fun label slot index => mass Ω ((atlas.chart label).field slot (frame.forms index))
  let errors := fun label slot t => traceAt frame.μ (weight label slot) cut t -
    a d * (atlas.chart label).volumeMass * t ^ d -
    polarity wall slot * b d * (atlas.chart label).wallMass * t ^ (d - 1)
  have summed := dynamic_sum Finset.univ (fun label t => ∑ slot ∈ slots d degree, errors label slot t)
    (fun label _ => dynamic_sum _ (errors label) (fun slot member =>
      (localWaves label slot member β hβ upper).dynamic domain cut))
  apply infimumBound_of_eventually_eq summed
  refine Eventually.of_forall fun t => ?_
  have total : (fun index => ∑ label, ∑ slot ∈ slots d degree, weight label slot index) =
      fun _ => (1 : ℝ) := by
    funext index
    unfold weight
    rw [atlas.resolution _ (frame.eigen index).1, frame.orth]
    simp
  have sign : (∑ slot ∈ slots d degree, polarity wall slot) = wall.sign * diffChoose (d - 1) degree :=
    HalfSpace.trace_eq wall (d - 1) degree
  have trace : (∑ label, ∑ slot ∈ slots d degree, traceAt frame.μ (weight label slot) cut t) =
      count frame.μ cut 1 t := by
    simp_rw [trace_sum (slots d degree) _ frame.discrete cut t]
    rw [trace_sum _ _ frame.discrete, total, unit_trace]
  unfold remainder FullSpec.positiveCount
  rw [div_one, (frame.dimensions cut (t ^ 2)).csSup_eq]
  rw [show ({index | cut.test (frame.μ index) (t ^ 2)}.ncard : ℝ) = count frame.μ cut 1 t by
    simp only [count, pow_one, mul_one]]
  simp only [errors, Finset.sum_sub_distrib, trace, Finset.sum_const,
    slots_card domain.1, nsmul_eq_mul, ← Finset.sum_mul, sign]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, atlas.bulk, atlas.boundary]
  ring

end Weyl.SystemDerivations
