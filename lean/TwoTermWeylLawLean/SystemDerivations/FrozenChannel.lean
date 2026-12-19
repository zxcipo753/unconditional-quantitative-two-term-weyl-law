module
public import TwoTermWeylLawLean.R7PlateFace

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal

namespace Weyl.SystemDerivations
open HalfSpace

variable {d order : ℕ}

structure Channel (d : ℕ) where
  incoming : V (d - 1) → ℝ → ℂ → Prop
  surfaceRoot : ℝ → Prop
  start : Option ℝ
  orientation : ℝ
  elliptic : Prop

structure Shift (d : ℕ) where
  phase : V (d - 1) → ℝ
  energy : ℝ

def reflection (angle : ℝ) : ℂ :=
  -Complex.exp ((-2 * (angle : ℂ)) * Complex.I)

def Channel.solves (symbol : Channel d) (data : Shift d) : Prop :=
  symbol.elliptic ∧ data.energy ∈ Icc (0 : ℝ) 1 ∧
  (∀ freq ∈ Ioc (0 : ℝ) 1, symbol.surfaceRoot freq ↔ freq ^ 2 = data.energy) ∧
  ∀ η ∈ ball (0 : V (d - 1)) 1,
    match symbol.start with
    | none => symbol.orientation * data.phase η ∈ Icc (0 : ℝ) (Real.pi / 2) ∧
        ∀ out, symbol.incoming η (height η) out ↔ out = reflection (data.phase η)
    | some origin => ∃ path : ℝ → ℝ, Continuous path ∧ path 0 = origin ∧
        path (height η) = data.phase η ∧
        ∀ speed out, symbol.incoming η speed out ↔ out = reflection (path speed)

def Shift.integral (order : ℕ) (data : Shift d) : ℝ :=
  let disk := if data.energy = 0 then 0 else
    volume.real (ball (0 : V (d - 1)) (data.energy ^ (-1 / (2 * (order : ℝ)))))
  (disk - (∫ η in ball (0 : V (d - 1)) 1, data.phase η) / Real.pi -
    volume.real (ball (0 : V (d - 1)) 1) / 4) / (2 * Real.pi) ^ (d - 1)

def confluentJets (order : ℕ) (radius : ℝ) : Matrix (Fin order) (Fin order) ℂ :=
  Matrix.of fun row col => (Nat.choose row.val col.val : ℂ) * (-radius : ℂ) ^ (row.val - col.val)

theorem confluent_det (order : ℕ) (radius : ℝ) : (confluentJets order radius).det = 1 := by
  have lower : (confluentJets order radius).IsLowerTriangular := by
    intro row col above
    have lt : row.val < col.val := above
    simp [confluentJets, Nat.choose_eq_zero_of_lt lt]
  rw [Matrix.det_of_isLowerTriangular _ lower]
  simp [confluentJets]

def jetChannel (d order : ℕ) : Channel d where
  incoming η speed out := Jets (Finset.Ico 1 order) (decay order η)
    (-(speed * Complex.I)) (speed * Complex.I) 1 out
  surfaceRoot freq := ∃ modes : Fin order → ℂ, Function.Injective modes ∧
    (∀ index, (1 - modes index ^ 2) ^ order = (freq : ℂ) ^ 2) ∧
    (Matrix.vandermonde modes).det = 0
  start := some 0
  orientation := 1
  elliptic := (∀ radius : ℝ, 0 < radius → (confluentJets order radius).det ≠ 0) ∧
    (∀ modes : Fin order → ℂ, Function.Injective modes →
    (Matrix.vandermonde modes).det ≠ 0) ∧
    ∀ η : V (d - 1), Set.InjOn (decay order η) (Finset.Ico 1 order) ∧
      ∀ index ∈ Finset.Ico 1 order, 0 < (decay order η index).re ∧
        ((‖η‖ : ℂ) ^ 2 - (-decay order η index) ^ 2) ^ order = 1

def jetShift (d order : ℕ) : Shift d := ⟨fun η => (angle order η (height η)).re, 0⟩

private theorem angle_continuous (order : ℕ) (η : V d) : Continuous (angle order η) := by
  unfold angle
  apply continuous_finsetSum
  intro index hi
  have hp := decay_pos η hi
  let root := decay order η index
  have hn (speed : ℝ) : 1 - (speed : ℂ) / root * Complex.I ≠ 0 := by
    have hroot : root ≠ 0 := by intro eq; change 0 < root.re at hp; simp [eq] at hp
    intro eq
    have hr : root = speed * Complex.I := by
      field_simp at eq
      rw [mul_zero] at eq
      exact sub_eq_zero.mp eq
    change 0 < root.re at hp
    simp [hr] at hp
  unfold Complex.arctan
  apply continuous_const.mul
  apply Continuous.clog
  · exact (continuous_const.add ((Complex.continuous_ofReal.div_const root).mul continuous_const)).div
      (continuous_const.sub ((Complex.continuous_ofReal.div_const root).mul continuous_const)) hn
  intro speed
  by_cases hz : speed = 0
  · subst speed; simp
  apply Or.inr
  rw [Complex.div_im, ← sub_div]
  apply div_ne_zero _ (Complex.normSq_pos.mpr (hn speed)).ne'
  have hroot : root ≠ 0 := by intro eq; change 0 < root.re at hp; simp [eq] at hp
  have hreal : ((speed : ℂ) / root).re ≠ 0 := by
    rw [Complex.div_re, Complex.ofReal_im, zero_mul, zero_div, add_zero, Complex.ofReal_re]
    exact div_ne_zero (mul_ne_zero hz hp.ne') (Complex.normSq_pos.mpr hroot).ne'
  change ((1 + (speed : ℂ) / root * Complex.I).im * _ - _ * _) ≠ 0
  simp only [Complex.add_im, Complex.one_im, Complex.mul_I_im, zero_add, Complex.sub_re,
    Complex.one_re, Complex.add_re, Complex.sub_im, zero_sub]
  intro heq
  apply hreal
  linear_combination heq / 2

theorem solve_jet (d order : ℕ) : (jetChannel d order).solves (jetShift d order) := by
  refine ⟨⟨fun _ _ => by rw [confluent_det]; exact one_ne_zero,
    fun _ hi => Matrix.det_vandermonde_ne_zero_iff.mpr hi,
    fun η => ⟨decay_inj order η, fun _ hj => ⟨decay_pos η hj, dispersion η hj⟩⟩⟩,
    ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · rintro freq ⟨hf, _⟩
    constructor
    · rintro ⟨_, hi, _, eq⟩
      exact (Matrix.det_vandermonde_ne_zero_iff.mpr hi eq).elim
    · exact fun eq => ((sq_pos_of_pos hf).ne' eq).elim
  intro η _
  refine ⟨fun speed => (angle order η speed).re, (angle_continuous order η).re,
    by simp [angle, Complex.arctan], rfl, ?_⟩
  intro speed out
  change Jets _ _ _ _ _ _ ↔ _
  rw [clamped_iff, reflected_phase]
  simp [reflection]

theorem jet_integral (hd : 2 ≤ d) (ho : 2 ≤ order) :
    (jetShift d order).integral order = clampCoeff order d := by
  rw [coefficient_eq hd ho]
  simp only [Shift.integral, jetShift, ite_true, Windows.ball_unit (show 0 < d - 1 by omega),
    penalty, delay, integral_div, b, a]
  ring

def confluentPair (first second : ℂ → ℂ) (root : ℂ) :=
  first root * deriv second root - deriv first root * second root

theorem moment_deriv (α radius : ℝ) (root : ℂ) : deriv (moment α radius) root = 2 * root := by
  have calcDeriv := ((hasDerivAt_id' root).pow 2).sub_const ((α : ℂ) * (radius : ℂ) ^ 2)
  exact calcDeriv.deriv.trans (by norm_num)

theorem force_deriv (α radius : ℝ) (root : ℂ) :
    deriv (force α radius) root = 3 * root ^ 2 - (2 - α) * (radius : ℂ) ^ 2 := by
  have calcDeriv := (hasDerivAt_id' root).mul (((hasDerivAt_id' root).pow 2).sub_const
    ((2 - (α : ℂ)) * (radius : ℂ) ^ 2))
  exact calcDeriv.deriv.trans (by simp only [Pi.pow_apply]; push_cast; ring)

theorem confluent_free (α radius : ℝ) :
    confluentPair (moment α radius) (force α radius) (-radius) =
      (((1 - α) * (3 + α) * radius ^ 4 : ℝ) : ℂ) := by
  rw [confluentPair, moment_deriv, force_deriv, moment, force]
  push_cast; ring

def twoRows (d : ℕ) (first second : ℝ → ℂ → ℂ) (orientation : ℝ)
    (threshold : Bool) : Channel d where
  incoming η _ out := ∃ ev, total (first ‖η‖) ‖η‖ out ev = 0 ∧ total (second ‖η‖) ‖η‖ out ev = 0
  surfaceRoot freq := (threshold = true ∨ freq < 1) ∧
    let slow := (-Real.sqrt (1 - freq) : ℂ)
    let fast := (-Real.sqrt (1 + freq) : ℂ)
    first 1 slow * second 1 fast - first 1 fast * second 1 slow = 0
  start := none
  orientation := orientation
  elliptic := (∀ radius : ℝ, 0 < radius →
    confluentPair (first radius) (second radius) (-radius) ≠ 0) ∧
    ∀ radius : ℝ, radius ^ 2 < 1 →
      first radius (-evanescent radius) ≠ 0 ∨ second radius (-evanescent radius) ≠ 0

def bending (d : ℕ) (α : ℝ) (value normal : Bool) :=
  twoRows d (if value then fun _ _ => 1 else if normal then fun _ => id else moment α)
    (if value then moment α else force α) (if normal then -1 else 1) (!normal)

private theorem inside {η : V d} (hη : η ∈ ball (0 : V d) 1) : ‖η‖ ^ 2 < 1 := by
  rw [mem_ball, dist_zero_right] at hη
  nlinarith [norm_nonneg η]

theorem solve_value (d : ℕ) (α : ℝ) : (bending d α true false).solves ⟨fun _ => 0, 0⟩ := by
  simp only [Channel.solves, bending, twoRows, ite_true, Bool.false_eq_true, ite_false]
  refine ⟨⟨?_, fun _ _ => Or.inl one_ne_zero⟩, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · intro radius hr
    simp [confluentPair, moment_deriv, hr.ne']
  · rintro freq ⟨hf, hu⟩
    simp only [moment, one_mul, neg_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (sub_nonneg.mpr hu), Real.sq_sqrt (by linarith : 0 ≤ 1 + freq)]
    constructor
    · rintro ⟨_, eq⟩
      have hh := congrArg Complex.re eq
      simp at hh
      linarith
    · exact fun eq => ((sq_pos_of_pos hf).ne' eq).elim
  intro η hη
  refine ⟨by simp; positivity, fun out => ?_⟩
  simp [supported_iff α (inside hη), reflection]

theorem solve_normal (d : ℕ) (α : ℝ) :
    (bending d α false true).solves ⟨fun _ => -Real.pi / 2, 0⟩ := by
  simp only [Channel.solves, bending, twoRows, ite_true, Bool.false_eq_true, ite_false]
  refine ⟨⟨?_, ?_⟩, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · intro radius hr
    have eq : confluentPair id (force α radius) (-radius) = -2 * (radius : ℂ) ^ 3 := by
      rw [confluentPair, deriv_id, force_deriv, force, id_eq]
      ring
    rw [eq]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))
  · intro radius _
    exact Or.inl (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by positivity : 0 < 1 + radius ^ 2)).ne'))
  · rintro freq ⟨hf, _⟩
    constructor
    · rintro ⟨ht, eq⟩
      have hl : freq < 1 := ht.resolve_left (by decide)
      have hs : (Real.sqrt (1 - freq) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hl)).ne'
      have hz : (Real.sqrt (1 + freq) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith : 0 < 1 + freq)).ne'
      simp only [force, id_eq, neg_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (sub_nonneg.mpr hl.le), Real.sq_sqrt (by linarith : 0 ≤ 1 + freq)] at eq
      push_cast at eq
      have hn := mul_ne_zero (mul_ne_zero hs hz) (Complex.ofReal_ne_zero.mpr hf.ne')
      exfalso; apply hn
      linear_combination eq / 2
    · exact fun eq => ((sq_pos_of_pos hf).ne' eq).elim
  intro η hη
  refine ⟨by constructor <;> linarith [Real.pi_pos], fun out => ?_⟩
  have he : reflection (-Real.pi / 2) = 1 := by
    unfold reflection
    push_cast
    rw [show (-2 : ℂ) * (-Real.pi / 2) * Complex.I = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I, neg_neg]
  simp [normal_iff α (inside hη), he]

theorem solve_free {α : ℝ} (hl : -1 < α) (hu : α < 1) :
    (bending d α false false).solves ⟨fun η => freeAngle α ‖η‖, surface α⟩ := by
  simp only [Channel.solves, bending, twoRows, Bool.false_eq_true, ite_false]
  refine ⟨⟨?_, ?_⟩, ⟨(surface_pos hl hu).1.le, (surface_le hl hu).1⟩, ?_, ?_⟩
  · intro radius hr
    rw [confluent_free]
    exact Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos (sub_pos.mpr hu)
      (by linarith)) (pow_pos hr 4)).ne'
  · intro radius _
    left
    have hpos := upper_pos hu radius
    simp only [moment, evanescent, neg_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + radius ^ 2)]
    intro eq
    have hh := congrArg Complex.re eq
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at hh
    unfold upper at hpos
    linarith
  · rintro freq ⟨hf, hb⟩
    simpa only [Bool.not_false, true_or, true_and] using
      (surface_determinant α hf hb).trans (surface_iff hl hu hf hb)
  intro η hη
  exact ⟨by simpa only [one_mul, mem_Icc] using free_bounds α ‖η‖, free_iff hu (inside hη)⟩

theorem value_integral (hd : 2 ≤ d) :
    (Shift.integral 2 (⟨fun _ => 0, 0⟩ : Shift d)) = -b d := by
  simp only [Shift.integral, ite_true, integral_zero, Windows.ball_unit (show 0 < d-1 by omega), b, a]
  ring

theorem normal_integral (hd : 2 ≤ d) :
    (Shift.integral 2 (⟨fun _ => -Real.pi / 2, 0⟩ : Shift d)) = b d := by
  simp only [Shift.integral, ite_true, setIntegral_const, smul_eq_mul,
    Windows.ball_unit (show 0 < d-1 by omega), b, a]
  field_simp; ring

theorem free_integral (hd : 2 ≤ d) {α : ℝ} (hl : -1 < α) (hu : α < 1) :
    (Shift.integral 2 (⟨fun η => freeAngle α ‖η‖, surface α⟩ : Shift d)) = freeCoeff d α := by
  simp only [Shift.integral, ite_eq_right (surface_pos hl hu).1.ne', Nat.cast_ofNat,
    show (2 : ℝ) * 2 = 4 by norm_num, show surface α ^ (-1 / 4 : ℝ) = surfaceRadius α by rfl,
    radius_volume hd hl hu,
    phase_ball hd, Windows.ball_unit (show 0 < d-1 by omega)]
  unfold freeCoeff surface centre spread b a
  ring

end Weyl.SystemDerivations
