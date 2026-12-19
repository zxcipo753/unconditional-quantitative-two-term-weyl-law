module
public import TwoTermWeylLawLean.R9Ivrii.SeriesChain
public import TwoTermWeylLawLean.R9Ivrii.TangentField
public import TwoTermWeylLawLean.R9Ivrii.TaylorComp
public import TwoTermWeylLawLean.R9Ivrii.ReverseIdentity
public import TwoTermWeylLawLean.R9Ivrii.GraphPosition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! ## Euclidean motion composition, formal inverse function theorem, and path reduction (§5.2)

Provides:
- Group operations on `Motion n` (`comp`, `apply`, `hyperplaneReflect`) and their action identities;
- The formal inverse function theorem for `MvPowerSeries (Fin n) ℝ` (`mvPowerSeries_formal_inverse`),
  built via `AgreeThrough` fixed-point iteration;
- Pushing a Euclidean `Motion n` across a `Graph n` (`Graph.transform`), preserving incidence,
  tangency (up to a unit scalar), transversality, and reflection;
- Pushing hyperplane reflections to the final isometry (`push_hyperplane`, `strip_hyperplanes`)
  and cancelling consecutive identical contacts (`cancel_identical`), preserving `Valid`,
  `IdentityOnLines`, and `action`. -/

@[expose] public section
noncomputable section

open MvPowerSeries MvPowerSeries.WithPiTopology Finset

namespace Ivrii.Formal

/-! ### Part 1: Euclidean `Motion n` algebra and hyperplane reflections -/

section MotionAlgebra

variable {n : ℕ}

def Motion.apply (g : Motion n) (p : V n) : V n :=
  g.rotate p + g.shift

def Motion.comp (g₁ g₂ : Motion n) : Motion n where
  O := g₁.O * g₂.O
  orthogonal := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g₁.O.transpose,
      g₁.orthogonal, Matrix.one_mul, g₂.orthogonal]
  t := g₁.O.mulVec g₂.t + g₁.t

theorem Motion.rotate_sub (g : Motion n) (x y : V n) :
    g.rotate (x - y) = g.rotate x - g.rotate y :=
  Matrix.mulVec_sub _ x y

theorem Motion.rotate_neg (g : Motion n) (x : V n) :
    g.rotate (-x) = -g.rotate x := by
  funext i
  simp [Motion.rotate, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

theorem Motion.comp_rotate (g₁ g₂ : Motion n) (x : V n) :
    (g₁.comp g₂).rotate x = g₁.rotate (g₂.rotate x) := by
  change ((g₁.O * g₂.O).map C).mulVec x = (g₁.O.map C).mulVec ((g₂.O.map C).mulVec x)
  rw [Matrix.map_mul, Matrix.mulVec_mulVec]

theorem Motion.comp_shift (g₁ g₂ : Motion n) :
    (g₁.comp g₂).shift = g₁.rotate g₂.shift + g₁.shift := by
  funext i
  change C (g₁.O.mulVec g₂.t i + g₁.t i) = (g₁.O.map C).mulVec (fun j => C (g₂.t j)) i + C (g₁.t i)
  rw [map_add]
  congr 1
  exact RingHom.map_mulVec C g₁.O g₂.t i

theorem Motion.comp_apply (g₁ g₂ : Motion n) (p : V n) :
    (g₁.comp g₂).apply p = g₁.apply (g₂.apply p) := by
  simp only [Motion.apply, Motion.comp_rotate, Motion.comp_shift, Motion.rotate_add, add_assoc]

theorem Motion.apply_add_smul (g : Motion n) (p u : V n) (s : R n) :
    g.apply (p + s • u) = g.apply p + s • g.rotate u := by
  simp only [Motion.apply, Motion.rotate_add, Motion.rotate_smul]
  abel

theorem Motion.rotate_undo_right (g : Motion n) (v : V n) :
    g.rotate (g.inverse.rotate v) = v := by
  have horth : g.O * g.O.transpose = 1 := mul_eq_one_comm.mp g.orthogonal
  change (g.O.map C).mulVec ((g.O.transpose.map C).mulVec v) = v
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, horth,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem Motion.inverse_apply (g : Motion n) (p : V n) :
    g.inverse.apply (g.apply p) = p := by
  simp only [Motion.apply, Motion.rotate_add, Motion.undo, Motion.inverse_shift, add_neg_cancel_right]

theorem Motion.apply_inverse (g : Motion n) (p : V n) :
    g.apply (g.inverse.apply p) = p := by
  simp only [Motion.apply, Motion.rotate_add, Motion.rotate_undo_right, Motion.inverse_shift,
    Motion.rotate_neg]
  abel

theorem Motion.rotate_constVec (g : Motion n) (v : Axis n → ℝ) :
    g.rotate (fun i => C (v i)) = fun i => C (g.O.mulVec v i) := by
  funext i
  exact (RingHom.map_mulVec C g.O v i).symm

theorem Motion.constantCoeff_rotate (g : Motion n) (v : V n) (i : Axis n) :
    constantCoeff (g.rotate v i) = g.O.mulVec (fun j => constantCoeff (v j)) i := by
  change constantCoeff (∑ j, C (g.O i j) * v j) = ∑ j, g.O i j * constantCoeff (v j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, constantCoeff_C]

theorem Motion.constantCoeff_apply (g : Motion n) (p : V n) (i : Axis n) :
    constantCoeff (g.apply p i) = g.O.mulVec (fun j => constantCoeff (p j)) i + g.t i := by
  simp only [Motion.apply, Pi.add_apply, map_add, Motion.constantCoeff_rotate, Motion.shift,
    constantCoeff_C]

/-- Orthogonal reflection across the affine hyperplane `{x | N · x = c}` (`N · N ≠ 0`). -/
def Motion.hyperplaneReflect (N : Axis n → ℝ) (hN : N ⬝ᵥ N ≠ 0) (c : ℝ) : Motion n where
  O := Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - (2 / (N ⬝ᵥ N)) * (N i * N j)
  orthogonal := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hsplit :
        (∑ k : Axis n, ((if k = i then (1 : ℝ) else 0) - 2 / (N ⬝ᵥ N) * (N k * N i)) *
          ((if k = j then (1 : ℝ) else 0) - 2 / (N ⬝ᵥ N) * (N k * N j))) =
        (∑ k : Axis n, (if k = i then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) -
        (2 / (N ⬝ᵥ N)) * (∑ k : Axis n, (if k = i then (1 : ℝ) else 0) * (N k * N j)) -
        (2 / (N ⬝ᵥ N)) * (∑ k : Axis n, (N k * N i) * (if k = j then (1 : ℝ) else 0)) +
        (2 / (N ⬝ᵥ N)) ^ 2 * (N i * N j) * (∑ k : Axis n, N k * N k) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsplit]
    have h1 : (∑ k : Axis n, (if k = i then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) =
        if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · simp
    have h2 : (∑ k : Axis n, (if k = i then (1 : ℝ) else 0) * (N k * N j)) = N i * N j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · simp
    have h3 : (∑ k : Axis n, (N k * N i) * (if k = j then (1 : ℝ) else 0)) = N j * N i := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · simp
    have h4 : (∑ k : Axis n, N k * N k) = N ⬝ᵥ N := rfl
    rw [h1, h2, h3, h4]
    field_simp [hN]
    ring
  t := fun i => (2 * c / (N ⬝ᵥ N)) * N i

theorem Motion.hyperplaneReflect_O_symm (N : Axis n → ℝ) (hN : N ⬝ᵥ N ≠ 0) (c : ℝ) :
    (Motion.hyperplaneReflect N hN c).O.transpose = (Motion.hyperplaneReflect N hN c).O := by
  ext i j
  simp only [Motion.hyperplaneReflect, Matrix.transpose_apply, Matrix.of_apply, eq_comm, mul_comm]

theorem Motion.hyperplaneReflect_rotate (N : Axis n → ℝ) (hN : N ⬝ᵥ N ≠ 0) (c : ℝ) (u : V n) :
    (Motion.hyperplaneReflect N hN c).rotate u =
      u - (C (2 / (N ⬝ᵥ N)) * (u ⬝ᵥ (fun j => C (N j)))) • (fun j => C (N j)) := by
  funext i
  change (∑ j, C ((if i = j then (1 : ℝ) else 0) - 2 / (N ⬝ᵥ N) * (N i * N j)) * u j) =
    u i - C (2 / (N ⬝ᵥ N)) * (∑ j, u j * C (N j)) * C (N i)
  have h1 : (∑ j, C ((if i = j then (1 : ℝ) else 0) - 2 / (N ⬝ᵥ N) * (N i * N j)) * u j) =
      (∑ j, C (if i = j then (1 : ℝ) else 0) * u j) -
      C (2 / (N ⬝ᵥ N)) * (∑ j, u j * C (N j)) * C (N i) := by
    simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · simp

theorem Motion.hyperplaneReflect_apply_of_incident (N : Axis n → ℝ) (hN : N ⬝ᵥ N ≠ 0) (c : ℝ)
    {p : V n} (hp : (fun j => C (N j)) ⬝ᵥ p = C c) :
    (Motion.hyperplaneReflect N hN c).apply p = p := by
  rw [Motion.apply, Motion.hyperplaneReflect_rotate]
  have hdot : p ⬝ᵥ (fun j => C (N j)) = C c := by rw [dotProduct_comm]; exact hp
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdot,
    Motion.shift, Motion.hyperplaneReflect, ← map_mul]
  have heq : 2 / (N ⬝ᵥ N) * c * N i = 2 * c / (N ⬝ᵥ N) * N i := by ring
  rw [heq, sub_add_cancel]

theorem Motion.hyperplaneReflect_eq_reflected (N : Axis n → ℝ) (hN : N ⬝ᵥ N ≠ 0) (c : ℝ)
    {u u' : V n}
    (href : ((fun j => (C (N j) : R n)) ⬝ᵥ (fun j => (C (N j) : R n))) • (u - u') =
      (2 * (u ⬝ᵥ (fun j => (C (N j) : R n)))) • (fun j => (C (N j) : R n))) :
    u' = (Motion.hyperplaneReflect N hN c).rotate u := by
  have hNsq : (fun j => (C (N j) : R n)) ⬝ᵥ (fun j => (C (N j) : R n)) = C (N ⬝ᵥ N) := by
    simp only [dotProduct, map_sum, map_mul]
  rw [hNsq] at href
  have hunit : (C (N ⬝ᵥ N) : R n) * C (N ⬝ᵥ N)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hN, map_one]
  rw [Motion.hyperplaneReflect_rotate]
  funext i
  have hi := congrFun href i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
  have hmul : C (N ⬝ᵥ N) * (u i - u' i) = 2 * (u ⬝ᵥ (fun j => C (N j))) * C (N i) := hi
  have hdiv : u i - u' i = C (2 / (N ⬝ᵥ N)) * (u ⬝ᵥ (fun j => C (N j))) * C (N i) := by
    calc u i - u' i = (C (N ⬝ᵥ N) * C (N ⬝ᵥ N)⁻¹) * (u i - u' i) := by rw [hunit, one_mul]
      _ = C (N ⬝ᵥ N)⁻¹ * (C (N ⬝ᵥ N) * (u i - u' i)) := by ring
      _ = C (N ⬝ᵥ N)⁻¹ * (2 * (u ⬝ᵥ (fun j => C (N j))) * C (N i)) := by rw [hmul]
      _ = (C (2 : ℝ) * C (N ⬝ᵥ N)⁻¹) * (u ⬝ᵥ (fun j => C (N j))) * C (N i) := by
        rw [show (2 : R n) = C (2 : ℝ) from (map_ofNat C 2).symm]; ring
      _ = C (2 / (N ⬝ᵥ N)) * (u ⬝ᵥ (fun j => C (N j))) * C (N i) := by
        rw [← map_mul, div_eq_mul_inv]
  linear_combination -hdiv

theorem Motion.hyperplaneReflect_action_eq (N : Axis n → ℝ) (hN : N ⬝ᵥ N ≠ 0) (c : ℝ)
    {p u : V n} (hp : (fun j => C (N j)) ⬝ᵥ p = C c) :
    (u - (Motion.hyperplaneReflect N hN c).rotate u) ⬝ᵥ p =
      -((Motion.hyperplaneReflect N hN c).rotate u) ⬝ᵥ (Motion.hyperplaneReflect N hN c).shift := by
  let g := Motion.hyperplaneReflect N hN c
  have hfix : g.rotate p + g.shift = p := Motion.hyperplaneReflect_apply_of_incident N hN c hp
  have h1 : u ⬝ᵥ p = g.rotate u ⬝ᵥ g.rotate p := (g.rotate_dot u p).symm
  have h2 : g.rotate u ⬝ᵥ (g.rotate p + g.shift) = g.rotate u ⬝ᵥ p := congrArg (g.rotate u ⬝ᵥ ·) hfix
  rw [dotProduct_add] at h2
  change (u - g.rotate u) ⬝ᵥ p = -(g.rotate u) ⬝ᵥ g.shift
  rw [sub_dotProduct, neg_dotProduct, h1, ← h2]
  ring

theorem Motion.hyperplaneReflect_comp_self (N : Axis n → ℝ) (hN : N ⬝ᵥ N ≠ 0) (c : ℝ) :
    (Motion.hyperplaneReflect N hN c).comp (Motion.hyperplaneReflect N hN c) = identityMotion n := by
  let g := Motion.hyperplaneReflect N hN c
  have hO : g.O * g.O = 1 := by
    calc g.O * g.O = g.O.transpose * g.O := by rw [Motion.hyperplaneReflect_O_symm N hN c]
      _ = 1 := g.orthogonal
  have hNt : g.O.mulVec g.t = -g.t := by
    have ht_eq : g.t = (2 * c / (N ⬝ᵥ N)) • N := rfl
    have hON : g.O.mulVec N = -N := by
      ext i
      change (∑ j, ((if i = j then (1 : ℝ) else 0) - 2 / (N ⬝ᵥ N) * (N i * N j)) * N j) = -N i
      have hs : (∑ j, ((if i = j then (1 : ℝ) else 0) - 2 / (N ⬝ᵥ N) * (N i * N j)) * N j) =
          (∑ j, (if i = j then (1 : ℝ) else 0) * N j) - (2 / (N ⬝ᵥ N)) * N i * (N ⬝ᵥ N) := by
        simp only [sub_mul, Finset.sum_sub_distrib, dotProduct, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hs]
      have h1 : (∑ j, (if i = j then (1 : ℝ) else 0) * N j) = N i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · simp
      rw [h1]
      field_simp [hN]
      ring
    rw [ht_eq, Matrix.mulVec_smul, hON, smul_neg]
  change Motion.mk (g.O * g.O) _ (g.O.mulVec g.t + g.t) = Motion.mk 1 _ 0
  congr 1
  rw [hNt, neg_add_cancel]

end MotionAlgebra

/-! ### Part 2: Formal Inverse Function Theorem for `MvPowerSeries (Fin n) ℝ` -/

section FormalIFT

variable {σ τ ρ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- Substitution associativity on centered formal power series. -/
theorem subst_subst [Fintype ρ] {a : σ → MvPowerSeries τ ℝ} {b : τ → MvPowerSeries ρ ℝ}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ j, constantCoeff (b j) = 0)
    (f : MvPowerSeries σ ℝ) :
    subst b (subst a f) = subst (fun i => subst b (a i)) f := by
  have hsa : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have hsb : HasSubst b := hasSubst_of_constantCoeff_zero hb
  have hsc : ∀ i, constantCoeff (subst b (a i)) = 0 := fun i =>
    (Ivrii.subst_center hb (a i)).trans (ha i)
  have hsab : HasSubst (fun i => subst b (a i)) := hasSubst_of_constantCoeff_zero hsc
  let : UniformSpace ℝ := ⊥
  refine (denseRange_toMvPowerSeries (R := ℝ) (σ := σ)).induction_on
    (p := fun g => subst b (subst a g) = subst (fun i => subst b (a i)) g) f ?_ ?_
  · exact isClosed_eq ((continuous_subst hsb).comp (continuous_subst hsa)) (continuous_subst hsab)
  · intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [MvPolynomial.coe_C, subst_C]
    | add p q hp hq =>
      simp only [MvPolynomial.coe_add, subst_add hsa, subst_add hsb, subst_add hsab, hp, hq]
    | mul_X p i hp =>
      simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, subst_mul hsa, subst_mul hsb,
        subst_mul hsab, subst_X hsa, subst_X hsab, hp]

omit [Fintype τ] [DecidableEq σ] in
/-- Substitution respects `AgreeThrough k`. -/
theorem agreeThrough_subst {a b : σ → MvPowerSeries τ ℝ}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    {k : ℕ} (hab : ∀ i, AgreeThrough k (a i) (b i)) (f : MvPowerSeries σ ℝ) :
    AgreeThrough k (subst a f) (subst b f) := by
  induction k generalizing f with
  | zero =>
    apply AgreeThrough.center
    rw [Ivrii.subst_center ha, Ivrii.subst_center hb]
  | succ k ih =>
    apply AgreeThrough.succ
    · rw [Ivrii.subst_center ha, Ivrii.subst_center hb]
    · intro j
      rw [subst_partial (hasSubst_of_constantCoeff_zero ha),
        subst_partial (hasSubst_of_constantCoeff_zero hb)]
      apply AgreeThrough.sum
      intro i _
      have hab_k : ∀ l, AgreeThrough k (a l) (b l) := fun l d hd => hab l d (Nat.le_succ_of_le hd)
      have hp_ab : AgreeThrough k (pderiv j (a i)) (pderiv j (b i)) := by
        intro d hd
        rw [coeff_pderiv, coeff_pderiv]
        have hd' : (d + Finsupp.single j 1).degree ≤ k + 1 := by
          rw [map_add, Finsupp.degree_single]; omega
        rw [hab i _ hd']
      exact (ih hab_k (pderiv i f)).mul hp_ab

omit [Fintype τ] [DecidableEq σ] in
/-- For a series `f` of order `≥ 2`, `AgreeThrough k a b` upgrades to `AgreeThrough (k + 1) (subst a f) (subst b f)`. -/
theorem agreeThrough_subst_order_two {a b : σ → MvPowerSeries τ ℝ}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    {k : ℕ} (hab : ∀ i, AgreeThrough k (a i) (b i))
    {f : MvPowerSeries σ ℝ} (_hf0 : constantCoeff f = 0)
    (hf1 : ∀ i, constantCoeff (pderiv i f) = 0) :
    AgreeThrough (k + 1) (MvPowerSeries.subst a f) (MvPowerSeries.subst b f) := by
  apply AgreeThrough.succ
  · rw [Ivrii.subst_center ha, Ivrii.subst_center hb]
  · intro j
    rw [subst_partial (hasSubst_of_constantCoeff_zero ha),
      subst_partial (hasSubst_of_constantCoeff_zero hb)]
    apply AgreeThrough.sum
    intro i _
    have h1 : AgreeThrough k (subst a (pderiv i f)) (subst b (pderiv i f)) :=
      agreeThrough_subst ha hb hab (pderiv i f)
    have h0a : constantCoeff (subst a (pderiv i f)) = 0 :=
      (Ivrii.subst_center ha _).trans (hf1 i)
    have h0b : constantCoeff (subst b (pderiv i f)) = 0 :=
      (Ivrii.subst_center hb _).trans (hf1 i)
    intro d hd
    classical
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, coeff_zero_eq_constantCoeff, h0a, h0b, zero_mul, zero_mul]
    · have hpos : 0 < p.1.degree := by
        rw [Nat.pos_iff_ne_zero]
        intro hz
        exact hp1 ((Finsupp.degree_eq_zero_iff p.1).mp hz)
      have hdeg1 : p.1.degree ≤ k := by rw [← hsum, map_add] at hd; omega
      have hdeg2 : p.2.degree + 1 ≤ k := by rw [← hsum, map_add] at hd; omega
      have hda : coeff p.1 (subst a (pderiv i f)) = coeff p.1 (subst b (pderiv i f)) := h1 p.1 hdeg1
      have hdb : coeff p.2 (pderiv j (a i)) = coeff p.2 (pderiv j (b i)) := by
        rw [coeff_pderiv, coeff_pderiv]
        have hdeg2' : (p.2 + Finsupp.single j 1).degree ≤ k := by
          rw [map_add, Finsupp.degree_single]; exact hdeg2
        rw [hab i _ hdeg2']
      rw [hda, hdb]

/-- Fixed-point iteration for inverting `X i + H i` where `H` has order `≥ 2`. -/
def iterInv (H : σ → MvPowerSeries σ ℝ) : ℕ → σ → MvPowerSeries σ ℝ
  | 0, _ => 0
  | k + 1, i => X i - subst (iterInv H k) (H i)

omit [DecidableEq σ] in
theorem iterInv_const {H : σ → MvPowerSeries σ ℝ} (hH0 : ∀ i, constantCoeff (H i) = 0) :
    ∀ k i, constantCoeff (iterInv H k i) = 0 := by
  intro k
  induction k with
  | zero => intro i; simp [iterInv]
  | succ k ih =>
    intro i
    simp only [iterInv, map_sub, constantCoeff_X, Ivrii.subst_center ih, hH0, sub_self]

omit [DecidableEq σ] in
theorem iterInv_agree {H : σ → MvPowerSeries σ ℝ}
    (hH0 : ∀ i, constantCoeff (H i) = 0) (hH1 : ∀ i j, constantCoeff (pderiv j (H i)) = 0) :
    ∀ k i, AgreeThrough k (iterInv H k i) (iterInv H (k + 1) i) := by
  intro k
  induction k with
  | zero =>
    intro i
    apply AgreeThrough.center
    rw [iterInv_const hH0, iterInv_const hH0]
  | succ k ih =>
    intro i
    have hsub := agreeThrough_subst_order_two (iterInv_const hH0 k) (iterInv_const hH0 (k + 1))
      ih (hH0 i) (hH1 i)
    intro d hd
    simp only [iterInv, map_sub, hsub d hd]

omit [DecidableEq σ] in
theorem iterInv_agree_le {H : σ → MvPowerSeries σ ℝ}
    (hH0 : ∀ i, constantCoeff (H i) = 0) (hH1 : ∀ i j, constantCoeff (pderiv j (H i)) = 0)
    {k m : ℕ} (hkm : k ≤ m) (i : σ) :
    AgreeThrough k (iterInv H k i) (iterInv H m i) := by
  induction hkm with
  | refl => exact AgreeThrough.refl _ _
  | @step m hkm ih =>
    intro d hd
    exact (ih d hd).trans (iterInv_agree hH0 hH1 m i d (hd.trans hkm))

/-- Coefficientwise limit of `iterInv H`. -/
def limitInv (H : σ → MvPowerSeries σ ℝ) (i : σ) : MvPowerSeries σ ℝ :=
  fun d => coeff d (iterInv H d.degree i)

omit [DecidableEq σ] in
theorem limitInv_agree {H : σ → MvPowerSeries σ ℝ}
    (hH0 : ∀ i, constantCoeff (H i) = 0) (hH1 : ∀ i j, constantCoeff (pderiv j (H i)) = 0)
    (k : ℕ) (i : σ) :
    AgreeThrough k (limitInv H i) (iterInv H k i) := by
  intro d hd
  exact iterInv_agree_le hH0 hH1 hd i d le_rfl

omit [Fintype σ] [DecidableEq σ] in
theorem limitInv_const {H : σ → MvPowerSeries σ ℝ}
    (_hH0 : ∀ i, constantCoeff (H i) = 0) (i : σ) :
    constantCoeff (limitInv H i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change coeff 0 (iterInv H (0 : σ →₀ ℕ).degree i) = 0
  simp [iterInv]

omit [DecidableEq σ] in
theorem limitInv_fixed {H : σ → MvPowerSeries σ ℝ}
    (hH0 : ∀ i, constantCoeff (H i) = 0) (hH1 : ∀ i j, constantCoeff (pderiv j (H i)) = 0)
    (i : σ) :
    limitInv H i = X i - subst (limitInv H) (H i) := by
  apply Ivrii.eq_of_agreeThrough
  intro k d hd
  have h1 : coeff d (limitInv H i) = coeff d (iterInv H (k + 1) i) :=
    limitInv_agree hH0 hH1 (k + 1) i d (Nat.le_succ_of_le hd)
  have h2 : AgreeThrough (k + 1) (subst (limitInv H) (H i)) (subst (iterInv H k) (H i)) :=
    agreeThrough_subst_order_two (limitInv_const hH0) (iterInv_const hH0 k)
      (limitInv_agree hH0 hH1 k) (hH0 i) (hH1 i)
  rw [h1, iterInv, map_sub, map_sub, h2 d (Nat.le_succ_of_le hd)]

omit [DecidableEq σ] in
/-- Right inverse for `Φ i = X i + H i` (`H` of order `≥ 2`). -/
theorem formal_right_inverse_unit {H : σ → MvPowerSeries σ ℝ}
    (hH0 : ∀ i, constantCoeff (H i) = 0) (hH1 : ∀ i j, constantCoeff (pderiv j (H i)) = 0) :
    ∃ Ψ : σ → MvPowerSeries σ ℝ, (∀ i, constantCoeff (Ψ i) = 0) ∧
      (∀ i, subst Ψ (X i + H i) = X i) := by
  refine ⟨limitInv H, limitInv_const hH0, fun i => ?_⟩
  have hs := hasSubst_of_constantCoeff_zero (limitInv_const hH0)
  rw [subst_add hs, subst_X hs, limitInv_fixed hH0 hH1 i, sub_add_cancel]

/-- **Formal Inverse Function Theorem** for `MvPowerSeries σ ℝ` (`[Fintype σ] [DecidableEq σ]`):
any centered endomorphism with nonsingular Jacobian at the origin has a two-sided formal inverse. -/
theorem mvPowerSeries_formal_inverse {Φ : σ → MvPowerSeries σ ℝ}
    (hΦ0 : ∀ i, constantCoeff (Φ i) = 0)
    (hdet : (Matrix.of fun i j => constantCoeff (pderiv j (Φ i))).det ≠ 0) :
    ∃ Ψ : σ → MvPowerSeries σ ℝ, (∀ i, constantCoeff (Ψ i) = 0) ∧
      (∀ i, subst Ψ (Φ i) = X i) ∧ (∀ i, subst Φ (Ψ i) = X i) := by
  let J : Matrix σ σ ℝ := Matrix.of fun i j => constantCoeff (pderiv j (Φ i))
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet
  let L : σ → MvPowerSeries σ ℝ := fun i => ∑ j, C (J⁻¹ i j) * X j
  have hL0 : ∀ i, constantCoeff (L i) = 0 := fun i => by
    simp [L, map_sum, map_mul, constantCoeff_X]
  let Φ' : σ → MvPowerSeries σ ℝ := fun i => subst L (Φ i)
  let H : σ → MvPowerSeries σ ℝ := fun i => Φ' i - X i
  have hΦ'0 : ∀ i, constantCoeff (Φ' i) = 0 := fun i => (Ivrii.subst_center hL0 (Φ i)).trans (hΦ0 i)
  have hH0 : ∀ i, constantCoeff (H i) = 0 := fun i => by simp [H, hΦ'0, constantCoeff_X]
  have hpL : ∀ k j, pderiv j (L k) = C (J⁻¹ k j) := fun k j => by
    simp only [L, map_sum, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero]
    rw [Finset.sum_eq_single j]
    · rw [pderiv_X_self, mul_one]
    · intro l _ hlj; rw [pderiv_X_of_ne hlj, mul_zero]
    · simp
  have hH1 : ∀ i j, constantCoeff (pderiv j (H i)) = 0 := fun i j => by
    simp only [H, Φ', map_sub, subst_partial (hasSubst_of_constantCoeff_zero hL0), hpL,
      map_sum, map_mul, Ivrii.subst_center hL0, constantCoeff_C]
    have hmul : (∑ k, constantCoeff (pderiv k (Φ i)) * J⁻¹ k j) = (J * J⁻¹) i j := rfl
    rw [hmul, Matrix.mul_nonsing_inv J hJu, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [pderiv_X_self]
    · simp [pderiv_X_of_ne hij, hij]
  obtain ⟨Ψ', hΨ'0, hΨ'inv⟩ := formal_right_inverse_unit hH0 hH1
  let Ψ : σ → MvPowerSeries σ ℝ := fun i => subst Ψ' (L i)
  have hΨ0 : ∀ i, constantCoeff (Ψ i) = 0 := fun i => (Ivrii.subst_center hΨ'0 (L i)).trans (hL0 i)
  have hright : ∀ i, subst Ψ (Φ i) = X i := fun i => by
    rw [← subst_subst hL0 hΨ'0 (Φ i)]
    have heq : Φ' i = X i + H i := by simp [H]
    exact (congrArg (subst Ψ') heq).trans (hΨ'inv i)
  -- Check that `Ψ` also has nonsingular Jacobian, hence its own right inverse `Φ₂`, forcing `Φ₂ = Φ`
  have hdetΨ : (Matrix.of fun i j => constantCoeff (pderiv j (Ψ i))).det ≠ 0 := by
    let JΨ : Matrix σ σ ℝ := Matrix.of fun i j => constantCoeff (pderiv j (Ψ i))
    have hprod : J * JΨ = 1 := by
      ext i j
      have hd := congrArg (fun f => constantCoeff (pderiv j f)) (hright i)
      rw [subst_partial (hasSubst_of_constantCoeff_zero hΨ0), map_sum] at hd
      simp only [map_mul, Ivrii.subst_center hΨ0] at hd
      have h1 : (J * JΨ) i j = ∑ k, constantCoeff (pderiv k (Φ i)) * constantCoeff (pderiv j (Ψ k)) := rfl
      rw [h1, hd, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [pderiv_X_self]
      · simp [pderiv_X_of_ne hij, hij]
    intro hz
    have h1 := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_one, hz, mul_zero] at h1
    exact zero_ne_one h1
  -- Apply the same right-inverse construction to `Ψ`
  let JΨ : Matrix σ σ ℝ := Matrix.of fun i j => constantCoeff (pderiv j (Ψ i))
  have hJΨu : IsUnit JΨ.det := isUnit_iff_ne_zero.mpr hdetΨ
  let L₂ : σ → MvPowerSeries σ ℝ := fun i => ∑ j, C (JΨ⁻¹ i j) * X j
  have hL₂0 : ∀ i, constantCoeff (L₂ i) = 0 := fun i => by
    simp [L₂, map_sum, map_mul, constantCoeff_X]
  let Ψ₂ : σ → MvPowerSeries σ ℝ := fun i => subst L₂ (Ψ i)
  let H₂ : σ → MvPowerSeries σ ℝ := fun i => Ψ₂ i - X i
  have hH₂0 : ∀ i, constantCoeff (H₂ i) = 0 := fun i => by
    simp [H₂, Ψ₂, Ivrii.subst_center hL₂0, hΨ0, constantCoeff_X]
  have hpL₂ : ∀ k j, pderiv j (L₂ k) = C (JΨ⁻¹ k j) := fun k j => by
    simp only [L₂, map_sum, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero]
    rw [Finset.sum_eq_single j]
    · rw [pderiv_X_self, mul_one]
    · intro l _ hlj; rw [pderiv_X_of_ne hlj, mul_zero]
    · simp
  have hH₂1 : ∀ i j, constantCoeff (pderiv j (H₂ i)) = 0 := fun i j => by
    simp only [H₂, Ψ₂, map_sub, subst_partial (hasSubst_of_constantCoeff_zero hL₂0), hpL₂,
      map_sum, map_mul, Ivrii.subst_center hL₂0, constantCoeff_C]
    have hmul : (∑ k, constantCoeff (pderiv k (Ψ i)) * JΨ⁻¹ k j) = (JΨ * JΨ⁻¹) i j := rfl
    rw [hmul, Matrix.mul_nonsing_inv JΨ hJΨu, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [pderiv_X_self]
    · simp [pderiv_X_of_ne hij, hij]
  obtain ⟨Φ₂', hΦ₂'0, hΦ₂'inv⟩ := formal_right_inverse_unit hH₂0 hH₂1
  let Φ₂ : σ → MvPowerSeries σ ℝ := fun i => subst Φ₂' (L₂ i)
  have hΦ₂0 : ∀ i, constantCoeff (Φ₂ i) = 0 := fun i => (Ivrii.subst_center hΦ₂'0 (L₂ i)).trans (hL₂0 i)
  have hright₂ : ∀ i, subst Φ₂ (Ψ i) = X i := fun i => by
    rw [← subst_subst hL₂0 hΦ₂'0 (Ψ i)]
    have heq : Ψ₂ i = X i + H₂ i := by simp [H₂]
    exact (congrArg (subst Φ₂') heq).trans (hΦ₂'inv i)
  have hΦeq : ∀ i, Φ₂ i = Φ i := fun i => by
    calc Φ₂ i = subst Φ₂ (X i) := (subst_X (hasSubst_of_constantCoeff_zero hΦ₂0) i).symm
      _ = subst Φ₂ (subst Ψ (Φ i)) := by rw [hright i]
      _ = subst (fun j => subst Φ₂ (Ψ j)) (Φ i) := subst_subst hΨ0 hΦ₂0 (Φ i)
      _ = subst X (Φ i) := by simp only [hright₂]
      _ = Φ i := by
        have hX : HasSubst (X : σ → MvPowerSeries σ ℝ) :=
          hasSubst_of_constantCoeff_zero fun j => constantCoeff_X j
        let : UniformSpace ℝ := ⊥
        refine (denseRange_toMvPowerSeries (R := ℝ) (σ := σ)).induction_on
          (p := fun g => subst X g = g) (Φ i)
          (isClosed_eq (continuous_subst hX) continuous_id) ?_
        intro p
        induction p using MvPolynomial.induction_on with
        | C r => simp [subst_C]
        | add p q hp hq => simp [subst_add hX, hp, hq]
        | mul_X p j hp => simp [subst_mul hX, subst_X hX, hp]
  exact ⟨Ψ, hΨ0, hright, fun i => by rw [← funext hΦeq]; exact hright₂ i⟩

end FormalIFT

/-! ### Part 3: Transforming a `Graph n` by a Euclidean `Motion n` -/

section GraphTransform

variable {n : ℕ}

/-- The center point of a `Graph n` in `ℝ^{n+1}`. -/
def Graph.center (G : Graph n) (j : Axis n) : ℝ :=
  match G.axes.symm j with
  | none => constantCoeff G.height
  | some i => G.base i

/-- The normal vector of a `Graph n` at its center point. -/
def Graph.centerNormal (G : Graph n) (j : Axis n) : ℝ :=
  match G.axes.symm j with
  | none => 1
  | some i => -constantCoeff (pderiv i G.height)

theorem Graph.centerNormal_ne_zero (G : Graph n) : G.centerNormal ≠ 0 := by
  intro h
  have h0 := congrFun h (G.axes none)
  simp [Graph.centerNormal] at h0

theorem Graph.center_eq_constantCoeff {G : Graph n} {p : V n} (hp : G.Incident p) (j : Axis n) :
    constantCoeff (p j) = G.center j := by
  obtain ⟨(_ | i), rfl⟩ := G.axes.surjective j
  · simp only [Graph.center, Equiv.symm_apply_apply, hp.2, Ivrii.subst_center hp.1]
  · simp only [Graph.center, Equiv.symm_apply_apply]
    have h0 := hp.1 i
    simp only [Graph.arg, map_sub, constantCoeff_C, sub_eq_zero] at h0
    exact h0

theorem Graph.centerNormal_eq_constantCoeff {G : Graph n} {p : V n} (hp : G.Incident p) (j : Axis n) :
    constantCoeff (G.normal p j) = G.centerNormal j := by
  obtain ⟨(_ | i), rfl⟩ := G.axes.surjective j
  · simp [Graph.normal, Graph.centerNormal]
  · simp [Graph.normal, Graph.centerNormal, Ivrii.subst_center hp.1]

/-- For any nonzero vector `w` in `ℝ^{n+1}`, there is a coordinate axis `e : Axes n` with `w (e none) ≠ 0`. -/
theorem exists_axes_nonzero {w : Axis n → ℝ} (hw : w ≠ 0) : ∃ e : Axes n, w (e none) ≠ 0 := by
  have hex : ∃ k : Axis n, w k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw (funext hall)
  obtain ⟨k, hk⟩ := hex
  let e₁ : Axes n := (Equiv.optionEquivSumPUnit (Fin n)).trans
    (Equiv.ofBijective (Sum.elim Fin.succ (fun _ => (0 : Axis n)))
      ⟨by
        rintro (i | ⟨⟩) (j | ⟨⟩) h
        · exact congrArg Sum.inl (Fin.succ_injective _ h)
        · exact absurd h (Fin.succ_ne_zero i)
        · exact absurd h.symm (Fin.succ_ne_zero j)
        · rfl,
       by
        intro x
        refine Fin.cases ⟨Sum.inr (), rfl⟩ (fun i => ⟨Sum.inl i, rfl⟩) x⟩)
  refine ⟨e₁.trans (Equiv.swap (e₁ none) k), ?_⟩
  simp [hk]

/-- Centered horizontal map `Φ : Fin n → MvPowerSeries (Fin n) ℝ` of `g(G.plot(x))` with respect to
chosen axes `e'`. -/
def Graph.rotHoriz (G : Graph n) (g : Motion n) (e' : Axes n) (i : Fin n) :
    MvPowerSeries (Fin n) ℝ :=
  (∑ j : Axis n, C (g.O (e' (some i)) j) * G.plot j) -
    C (g.O.mulVec G.center (e' (some i)))

theorem Graph.rotHoriz_const (G : Graph n) (g : Motion n) (e' : Axes n) (i : Fin n) :
    constantCoeff (G.rotHoriz g e' i) = 0 := by
  simp only [Graph.rotHoriz, map_sub, map_sum, map_mul, constantCoeff_C, Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Axis n, constantCoeff (G.plot j) = G.center j := fun j => by
    obtain ⟨(_ | k), rfl⟩ := G.axes.surjective j
    · simp [Graph.plot, Graph.center]
    · simp [Graph.plot, Graph.center, constantCoeff_X]
  simp only [hterm, sub_self]

/-- The Jacobian of `G.rotHoriz g e'` is nonsingular whenever `(g.O.mulVec G.centerNormal) (e' none) ≠ 0`. -/
theorem Graph.rotHoriz_det_ne_zero (G : Graph n) (g : Motion n) (e' : Axes n)
    (hne : g.O.mulVec G.centerNormal (e' none) ≠ 0) :
    (Matrix.of fun i j => constantCoeff (pderiv j (G.rotHoriz g e' i))).det ≠ 0 := by
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => constantCoeff (pderiv j (G.rotHoriz g e' i))
  intro hdet0
  obtain ⟨v, hv_ne, hJv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  -- Tangent vector `w : Axis n → ℝ` of `G` at its center corresponding to `v : Fin n → ℝ`
  let w : Axis n → ℝ := fun a =>
    match G.axes.symm a with
    | none => ∑ j : Fin n, constantCoeff (pderiv j G.height) * v j
    | some j => v j
  have hp_plot : ∀ (a : Axis n) (j : Fin n),
      constantCoeff (pderiv j (G.plot a)) =
        match G.axes.symm a with
        | none => constantCoeff (pderiv j G.height)
        | some k => if k = j then 1 else 0 := fun a j => by
    obtain ⟨(_ | k), rfl⟩ := G.axes.surjective a
    · simp [Graph.plot]
    · simp only [Graph.plot, Equiv.symm_apply_apply, map_add, pderiv_C, add_zero]
      by_cases hkj : k = j
      · subst hkj; simp [pderiv_X_self]
      · simp [pderiv_X_of_ne hkj, hkj]
  have hw_dot : G.centerNormal ⬝ᵥ w = 0 := by
    unfold dotProduct
    rw [← Equiv.sum_comp G.axes, Fintype.sum_option]
    simp only [Graph.centerNormal, w, Equiv.symm_apply_apply, one_mul, neg_mul,
      Finset.sum_neg_distrib, add_neg_cancel]
  have hOw_horiz : ∀ i : Fin n, g.O.mulVec w (e' (some i)) = 0 := fun i => by
    have h0 := congrFun hJv i
    have heq : J.mulVec v i = g.O.mulVec w (e' (some i)) := by
      simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, Graph.rotHoriz, map_sub, pderiv_C,
        map_sum, Derivation.leibniz, smul_eq_mul, mul_zero, add_zero, map_mul, constantCoeff_C,
        Finset.sum_const_zero, sub_zero, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      obtain ⟨(_ | k), rfl⟩ := G.axes.surjective a
      · simp only [w, Equiv.symm_apply_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [hp_plot]; simp
      · simp only [w, Equiv.symm_apply_apply]
        rw [Finset.sum_eq_single k]
        · rw [hp_plot]; simp
        · intro j _ hjk; rw [hp_plot]; simp [Ne.symm hjk]
        · simp
    exact heq.symm.trans h0
  have hOw_orth : (g.O.mulVec G.centerNormal) ⬝ᵥ (g.O.mulVec w) = 0 := by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, g.orthogonal, Matrix.one_mulVec,
      dotProduct_comm]
    exact hw_dot
  have hOw_none : g.O.mulVec w (e' none) = 0 := by
    unfold dotProduct at hOw_orth
    rw [← Equiv.sum_comp e', Fintype.sum_option] at hOw_orth
    have hsum0 : (∑ i : Fin n, g.O.mulVec G.centerNormal (e' (some i)) * g.O.mulVec w (e' (some i))) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hOw_horiz i, mul_zero]
    rw [hsum0, add_zero] at hOw_orth
    exact (mul_eq_zero.mp hOw_orth).resolve_left hne
  have hOw_zero : g.O.mulVec w = 0 := by
    funext a
    obtain ⟨(_ | i), rfl⟩ := e'.surjective a
    · exact hOw_none
    · exact hOw_horiz i
  have hw_zero : w = 0 := by
    have h1 := congrArg g.O.transpose.mulVec hOw_zero
    rw [Matrix.mulVec_mulVec, g.orthogonal, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  apply hv_ne
  funext j
  have h2 := congrFun hw_zero (G.axes (some j))
  simpa [w] using h2

/-- Push a `Graph n` forward under a Euclidean isometry `g : Motion n`. -/
def Graph.transform (G : Graph n) (g : Motion n) : Graph n :=
  have hN' : g.O.mulVec G.centerNormal ≠ 0 := by
    intro h0
    have h1 := congrArg g.O.transpose.mulVec h0
    rw [Matrix.mulVec_mulVec, g.orthogonal, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact G.centerNormal_ne_zero h1
  let e' := (exists_axes_nonzero hN').choose
  let he' := (exists_axes_nonzero hN').choose_spec
  let Ψ := (mvPowerSeries_formal_inverse (G.rotHoriz_const g e') (G.rotHoriz_det_ne_zero g e' he')).choose
  { axes := e'
    base := fun i => g.O.mulVec G.center (e' (some i)) + g.t (e' (some i))
    height := subst Ψ ((∑ j : Axis n, C (g.O (e' none) j) * G.plot j) + C (g.t (e' none))) }

theorem Graph.transform_incident (G : Graph n) (g : Motion n) {p : V n} (hp : G.Incident p) :
    (G.transform g).Incident (g.apply p) := by
  have hN' : g.O.mulVec G.centerNormal ≠ 0 := by
    intro h0
    have h1 := congrArg g.O.transpose.mulVec h0
    rw [Matrix.mulVec_mulVec, g.orthogonal, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact G.centerNormal_ne_zero h1
  let e' := (exists_axes_nonzero hN').choose
  let he' := (exists_axes_nonzero hN').choose_spec
  let hIFT := mvPowerSeries_formal_inverse (G.rotHoriz_const g e') (G.rotHoriz_det_ne_zero g e' he')
  let Ψ := hIFT.choose
  have hΨ0 : ∀ i, constantCoeff (Ψ i) = 0 := hIFT.choose_spec.1
  have hΨ_left : ∀ i, subst (G.rotHoriz g e') (Ψ i) = X i := hIFT.choose_spec.2.2
  have harg_eq : ∀ i : Fin n, (G.transform g).arg (g.apply p) i = subst (G.arg p) (G.rotHoriz g e' i) := fun i => by
    change (g.apply p (e' (some i))) - C (g.O.mulVec G.center (e' (some i)) + g.t (e' (some i))) =
      subst (G.arg p) ((∑ j : Axis n, C (g.O (e' (some i)) j) * G.plot j) -
        C (g.O.mulVec G.center (e' (some i))))
    have hs := hasSubst_of_constantCoeff_zero hp.1
    rw [subst_sub hs, subst_C, map_add, Motion.apply, Pi.add_apply, Motion.shift]
    have hsum : subst (G.arg p) (∑ j : Axis n, C (g.O (e' (some i)) j) * G.plot j) =
        g.rotate p (e' (some i)) := by
      rw [← substAlgHom_apply hs, map_sum]
      change (∑ j, substAlgHom hs (C (g.O (e' (some i)) j) * G.plot j)) = ∑ j, C (g.O (e' (some i)) j) * p j
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, substAlgHom_apply, subst_C, show substAlgHom hs (G.plot j) = p j from congrFun hp.plot j]
    rw [hsum]
    ring
  have hconst : ∀ i : Fin n, constantCoeff ((G.transform g).arg (g.apply p) i) = 0 := fun i => by
    rw [harg_eq i, Ivrii.subst_center hp.1, G.rotHoriz_const]
  refine ⟨hconst, ?_⟩
  change g.apply p (e' none) =
    subst ((G.transform g).arg (g.apply p))
      (subst Ψ ((∑ j : Axis n, C (g.O (e' none) j) * G.plot j) + C (g.t (e' none))))
  rw [subst_subst hΨ0 hconst]
  have hcomp : (fun i => subst ((G.transform g).arg (g.apply p)) (Ψ i)) = G.arg p := by
    funext i
    rw [show (G.transform g).arg (g.apply p) = fun k => subst (G.arg p) (G.rotHoriz g e' k) from
      funext harg_eq]
    rw [← subst_subst (G.rotHoriz_const g e') hp.1 (Ψ i), hΨ_left i,
      subst_X (hasSubst_of_constantCoeff_zero hp.1)]
  rw [hcomp]
  have hs := hasSubst_of_constantCoeff_zero hp.1
  rw [subst_add hs, subst_C, Motion.apply, Pi.add_apply, Motion.shift]
  congr 1
  rw [← substAlgHom_apply hs, map_sum]
  change (∑ j, C (g.O (e' none) j) * p j) = ∑ j, substAlgHom hs (C (g.O (e' none) j) * G.plot j)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, substAlgHom_apply, subst_C, show substAlgHom hs (G.plot j) = p j from congrFun hp.plot j]

/-- For a full incident contact, the transformed graph's normal is a unit multiple of the rotated normal. -/
theorem Graph.transform_normal_prop {G : Graph n} (g : Motion n) {p u : V n}
    (hf : Full p u) (hu : u ⬝ᵥ u = 1) (hp : G.Incident p)
    (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0) :
    ∃ a : R n, constantCoeff a ≠ 0 ∧
      (G.transform g).normal (g.apply p) = a • g.rotate (G.normal p) := by
  have hp' : (G.transform g).Incident (g.apply p) := G.transform_incident g hp
  let N := G.normal p
  let N' := (G.transform g).normal (g.apply p)
  have htan : ∀ X : V n, N ⬝ᵥ X = 0 → g.inverse.rotate N' ⬝ᵥ X = 0 := by
    intro X hX
    obtain ⟨w, hw, _⟩ := lift_motion hf hu hp ht hX (Y := 0) (dotProduct_zero _)
    have hd : N' ⬝ᵥ (fun i => vary w (g.apply p i)) = 0 := by
      have h1 : ∀ j : Vars n, N' ⬝ᵥ diff j (g.apply p) = 0 := fun j => Graph.normal_diff hp' j
      simp only [dotProduct, vary_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : (∑ i, N' i * (w j * pderiv j (g.apply p i))) = w j * (N' ⬝ᵥ diff j (g.apply p)) := by
        simp only [dotProduct, diff, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hj, h1 j, mul_zero]
    have hvg : (fun i => vary w (g.apply p i)) = g.rotate X := by
      funext i
      simp only [Motion.apply, Motion.rotate, Motion.shift, Pi.add_apply, map_add, vary_const,
        add_zero, Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul,
        Matrix.map_apply, mul_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (C (g.O i j) * ·) (congrFun hw j)
    rw [hvg] at hd
    have hdot := g.rotate_dot (g.inverse.rotate N') X
    rw [g.rotate_undo_right] at hdot
    exact hdot.symm.trans hd
  have hNk : N (G.axes none) = 1 := by simp [N, Graph.normal]
  have hN'ne : g.inverse.rotate N' ≠ 0 := by
    intro h0
    have h1 := congrArg g.rotate h0
    rw [g.rotate_undo_right, Motion.rotate, Matrix.mulVec_zero] at h1
    have h2 := congrFun h1 ((G.transform g).axes none)
    simp [N', Graph.normal] at h2
  obtain ⟨a, _, ha⟩ := tangent_proportional hNk hN'ne htan
  have hN'eq : N' = a • g.rotate N := by
    have hinv : g.inverse.rotate N' = a • N := funext ha
    have hrot := congrArg g.rotate hinv
    rw [g.rotate_undo_right, g.rotate_smul] at hrot
    exact hrot
  have ha_const : constantCoeff a ≠ 0 := by
    intro ha0
    have hc := congrArg (fun v => constantCoeff (v ((G.transform g).axes none))) hN'eq
    simp only [N', Graph.normal, Equiv.symm_apply_apply, map_one, Pi.smul_apply, smul_eq_mul,
      map_mul, ha0, zero_mul] at hc
    exact one_ne_zero hc
  exact ⟨a, ha_const, hN'eq⟩

end GraphTransform

/-! ### Part 4: Hyperplane push & identical-contact cancellation (§5.2) -/

section PathOps

variable {n : ℕ}

/-- A single contact `i` on `P` is a fixed affine hyperplane. -/
def IsHyperplaneStep (P : Path n) (i : ℕ) : Prop :=
  ∀ j, ∃ r : ℝ, (P.graph i).normal (P.p (i + 1)) j = C r

/-- Conjugate a `Valid` path `P` (of length `q`) globally by a Euclidean isometry `g`. -/
def Path.transformAll (P : Path n) (g : Motion n) : Path n where
  p k := g.apply (P.p k)
  u k := g.rotate (P.u k)
  travel k := P.travel k
  graph k := (P.graph k).transform g

/-- Splice out a hyperplane reflection at step `k < q + 1`, pushing its reflection isometry
across steps `k + 1 .. q` and composing it into the final isometry. -/
theorem push_hyperplane {q k : ℕ} {P : Path n} {g : Motion n}
    (hv : Valid (q + 1) P) (hi : IdentityOnLines (q + 1) P g)
    (hk : k < q + 1) (hplane : IsHyperplaneStep P k) :
    ∃ (P' : Path n) (g' : Motion n),
      Valid q P' ∧ IdentityOnLines q P' g' ∧ action q P' g' = action (q + 1) P g := by
  let N_ser := (P.graph k).normal (P.p (k + 1))
  let N : Axis n → ℝ := fun j => constantCoeff (N_ser j)
  have hN_eq : ∀ j, N_ser j = C (N j) := fun j => by
    obtain ⟨r, hr⟩ := hplane j
    have : N j = r := by dsimp only [N, N_ser]; rw [hr, constantCoeff_C]
    rw [this]; exact hr
  have hN_ne : N ⬝ᵥ N ≠ 0 := by
    intro h0
    apply normal_sq_ne hv hk
    change N_ser ⬝ᵥ N_ser = 0
    have h1 : N_ser ⬝ᵥ N_ser = C (N ⬝ᵥ N) := by
      simp only [dotProduct, hN_eq, ← map_mul, ← map_sum]
    rw [h1, h0, map_zero]
  have hoff_const : ∃ c : ℝ, (fun j => C (N j)) ⬝ᵥ P.p (k + 1) = C c := by
    have hfixed : FixedNormals (P.suffix k) 1 := by
      intro i hi1
      obtain rfl : i = 0 := by omega
      exact hplane
    obtain ⟨c, hc⟩ := fixed_offset (hv.suffix (by omega)) hfixed Nat.one_pos
    refine ⟨c, ?_⟩
    convert hc using 1
    simp only [Path.suffix, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [← hN_eq j]; rfl
  obtain ⟨c, hc⟩ := hoff_const
  let R := Motion.hyperplaneReflect N hN_ne c
  have hR_fix : R.apply (P.p (k + 1)) = P.p (k + 1) :=
    Motion.hyperplaneReflect_apply_of_incident N hN_ne c hc
  have hR_u : P.u (k + 1) = R.rotate (P.u k) := by
    apply Motion.hyperplaneReflect_eq_reflected N hN_ne c
    have href := hv.reflection k hk
    simpa only [show (P.graph k).normal (P.p (k + 1)) = fun j => C (N j) from funext hN_eq] using href
  have hR_u_inv : R.rotate (P.u (k + 1)) = P.u k := by
    rw [hR_u, ← Motion.comp_rotate, Motion.hyperplaneReflect_comp_self, identity_rotate]
  have hR_apply_inv : ∀ x : V n, R.apply (R.apply x) = x := fun x => by
    rw [← Motion.comp_apply, Motion.hyperplaneReflect_comp_self]
    simp [Motion.apply]
  have hR_rot_inv : ∀ x : V n, R.rotate (R.rotate x) = x := fun x => by
    rw [← Motion.comp_rotate, Motion.hyperplaneReflect_comp_self, identity_rotate]
  -- Define `P'`: unchanged for `i ≤ k`, conjugated by `R` for `i ≥ k + 1` (shifted left by 1)
  let P' : Path n := {
    p := fun i => if i ≤ k then P.p i else R.apply (P.p (i + 1))
    u := fun i => if i < k then P.u i else R.rotate (P.u (i + 1))
    travel := fun i =>
      if i < k then P.travel i
      else if i = k then P.travel k + P.travel (k + 1)
      else P.travel (i + 1)
    graph := fun i => if i < k then P.graph i else (P.graph (i + 1)).transform R }
  let g' : Motion n := g.comp R
  have hP'_u_k : P'.u k = P.u k := by simp [P', hR_u_inv]
  have hP'_u_le : ∀ i ≤ k, P'.u i = P.u i := fun i hik => by
    by_cases hlt : i < k
    · simp [P', hlt]
    · obtain rfl : i = k := by omega
      exact hP'_u_k
  have hP'_u_gt : ∀ i, k ≤ i → P'.u i = R.rotate (P.u (i + 1)) := fun i hki => by
    simp [P', Nat.not_lt.mpr hki]
  have hP'_p_gt : ∀ i, k ≤ i → P'.p (i + 1) = R.apply (P.p (i + 2)) := fun i hki => by
    simp [P', show ¬(i + 1 ≤ k) by omega]
  have hv' : Valid q P' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- full
      have hp0 : P'.p 0 = P.p 0 := by simp [P']
      have hu0 : P'.u 0 = P.u 0 := hP'_u_le 0 (Nat.zero_le k)
      rw [hp0, hu0]; exact hv.full
    · -- unit
      intro i hiq
      by_cases hlt : i < k
      · simp [P', hlt, hv.unit i (by omega)]
      · simp only [P', hlt, ↓reduceIte]
        rw [R.rotate_dot, hv.unit (i + 1) (by omega)]
    · -- line
      intro i hiq
      by_cases hlt : i < k
      · have hle : i + 1 ≤ k := hlt
        simp only [P', hlt, hle, le_of_lt hlt, ↓reduceIte]
        exact hv.line i (by omega)
      · by_cases heq : i = k
        · subst i
          simp only [P', lt_irrefl, ↓reduceIte, le_refl, show ¬(k + 1 ≤ k) by omega]
          rw [hR_u_inv, hv.line (k + 1) (by omega), R.apply_add_smul, hR_fix,
            hv.line k hk, hR_u_inv, add_smul, add_assoc]
        · have hgt : k < i := by omega
          simp only [P', show ¬(i < k) by omega, show ¬(i = k) by omega,
            show ¬(i ≤ k) by omega, show ¬(i + 1 ≤ k) by omega, ↓reduceIte]
          rw [hv.line (i + 1) (by omega), R.apply_add_smul]
    · -- incidence
      intro i hiq
      by_cases hlt : i < k
      · simp only [P', hlt, show i + 1 ≤ k by omega, ↓reduceIte]
        exact hv.incidence i (by omega)
      · simp only [P', hlt, show ¬(i + 1 ≤ k) by omega, ↓reduceIte]
        exact (P.graph (i + 1)).transform_incident R (hv.incidence (i + 1) (by omega))
    · -- transverse
      intro i hiq
      by_cases hlt : i < k
      · simp only [P', hlt, show i + 1 ≤ k by omega, ↓reduceIte]
        exact hv.transverse i (by omega)
      · simp only [P', hlt, show ¬(i + 1 ≤ k) by omega, ↓reduceIte]
        have hfull_step : Full (P.p (i + 2)) (P.u (i + 1)) := by
          rw [hv.line (i + 1) (by omega)]
          exact (hv.full_at (i + 1) (by omega)).shift _
        obtain ⟨a, ha0, hNeq⟩ := (P.graph (i + 1)).transform_normal_prop R hfull_step
          (hv.unit (i + 1) (by omega)) (hv.incidence (i + 1) (by omega)) (hv.transverse (i + 1) (by omega))
        rw [hNeq, dotProduct_smul, smul_eq_mul, R.rotate_dot, map_mul]
        exact mul_ne_zero ha0 (hv.transverse (i + 1) (by omega))
    · -- reflection
      intro i hiq
      by_cases hlt : i < k
      · have hle : i + 1 ≤ k := hlt
        simp only [P', hlt, hle, ↓reduceIte]
        rw [show (if i + 1 < k then P.u (i + 1) else R.rotate (P.u (i + 1 + 1))) = P.u (i + 1) from by
          by_cases h1 : i + 1 < k
          · simp [h1]
          · have h2 : i + 1 = k := by omega
            simp [h2, hR_u_inv]]
        exact hv.reflection i (by omega)
      · simp only [P', hlt, show ¬(i + 1 < k) by omega, show ¬(i + 1 ≤ k) by omega, ↓reduceIte]
        have hfull_step : Full (P.p (i + 2)) (P.u (i + 1)) := by
          rw [hv.line (i + 1) (by omega)]
          exact (hv.full_at (i + 1) (by omega)).shift _
        obtain ⟨a, _, hNeq⟩ := (P.graph (i + 1)).transform_normal_prop R hfull_step
          (hv.unit (i + 1) (by omega)) (hv.incidence (i + 1) (by omega)) (hv.transverse (i + 1) (by omega))
        rw [hNeq]
        let N₁ := (P.graph (i + 1)).normal (P.p (i + 2))
        have h1 : (a • R.rotate N₁) ⬝ᵥ (a • R.rotate N₁) = (a * a) * (N₁ ⬝ᵥ N₁) := by
          rw [smul_dotProduct, dotProduct_smul, R.rotate_dot, smul_eq_mul, smul_eq_mul]; ring
        have h2 : R.rotate (P.u (i + 1)) ⬝ᵥ (a • R.rotate N₁) = a * (P.u (i + 1) ⬝ᵥ N₁) := by
          rw [dotProduct_smul, R.rotate_dot, smul_eq_mul]
        rw [h1, h2, ← R.rotate_sub, smul_smul]
        have href := congrArg (fun v => (a * a) • R.rotate v) (hv.reflection (i + 1) (by omega))
        simp only [R.rotate_smul, smul_smul] at href
        convert href using 2
        ring
  have hi' : IdentityOnLines q P' g' := by
    have hq_u : g'.rotate (P'.u q) = P'.u 0 := by
      rw [hP'_u_le 0 (Nat.zero_le k)]
      by_cases hqk : q < k
      · omega
      · rw [hP'_u_gt q (by omega), Motion.comp_rotate, hR_rot_inv]
        exact hi.1
    refine ⟨hq_u, ?_⟩
    obtain ⟨s, hs⟩ := hi.2
    by_cases hqk : q = k
    · subst hqk
      refine ⟨s + P.travel q, ?_⟩
      rw [hP'_u_le 0 (Nat.zero_le q)]
      simp only [P', Nat.zero_le, ↓reduceIte, le_refl]
      change P.p 0 = g'.apply (P.p q) + (s + P.travel q) • P.u 0
      have hl : P.p q = P.p (q + 1) + (-P.travel q) • P.u q := by
        rw [hv.line q hk, neg_smul, add_neg_cancel_right]
      rw [hl, Motion.comp_apply, R.apply_add_smul, hR_fix, ← hR_u, g.apply_add_smul, hi.1, hs,
        Motion.apply, add_smul, neg_smul]
      abel
    · refine ⟨s, ?_⟩
      have hgt : ¬(q ≤ k) := by omega
      rw [hP'_u_le 0 (Nat.zero_le k)]
      simp only [P', Nat.zero_le, hgt, ↓reduceIte]
      change P.p 0 = g'.apply (R.apply (P.p (q + 1))) + s • P.u 0
      rw [Motion.comp_apply, hR_apply_inv]
      exact hs
  -- Action equality via `signed_action`!
  have hact : action q P' g' = action (q + 1) P g := by
    obtain ⟨s, hs⟩ := hi.2
    have hact_orig := signed_action hv hi.1 hs
    by_cases hqk : q = k
    · subst hqk
      have hs' : P'.p 0 = g'.rotate (P'.p q) + g'.shift + (s + P.travel q) • P'.u 0 := by
        rw [hP'_u_le 0 (Nat.zero_le q)]
        simp only [P', Nat.zero_le, ↓reduceIte, le_refl]
        change P.p 0 = g'.apply (P.p q) + (s + P.travel q) • P.u 0
        have hl : P.p q = P.p (q + 1) + (-P.travel q) • P.u q := by
          rw [hv.line q hk, neg_smul, add_neg_cancel_right]
        rw [hl, Motion.comp_apply, R.apply_add_smul, hR_fix, ← hR_u, g.apply_add_smul, hi.1, hs,
          Motion.apply, add_smul, neg_smul]
        abel
      rw [signed_action hv' hi'.1 hs', hact_orig, Finset.sum_range_succ]
      have hsum_eq : (∑ i ∈ Finset.range q, P'.travel i) = ∑ i ∈ Finset.range q, P.travel i := by
        refine Finset.sum_congr rfl fun i hi' => ?_
        have hlt : i < q := Finset.mem_range.mp hi'
        simp [P', hlt]
      rw [hsum_eq]; ring
    · have hgt : k < q := by omega
      have hs' : P'.p 0 = g'.rotate (P'.p q) + g'.shift + s • P'.u 0 := by
        rw [hP'_u_le 0 (Nat.zero_le k)]
        simp only [P', Nat.zero_le, show ¬(q ≤ k) by omega, ↓reduceIte]
        change P.p 0 = g'.apply (R.apply (P.p (q + 1))) + s • P.u 0
        rw [Motion.comp_apply, hR_apply_inv]
        exact hs
      rw [signed_action hv' hi'.1 hs', hact_orig]
      congr 1
      -- Show `∑ i < q, P'.travel i = ∑ i < q + 1, P.travel i`
      have hL : (∑ i ∈ Finset.range q, P'.travel i) =
          (∑ i ∈ Finset.range k, P.travel i) + (P.travel k + P.travel (k + 1)) +
            (∑ j ∈ Finset.range (q - k - 1), P.travel (k + 2 + j)) := by
        have hq_split : q = k + 1 + (q - k - 1) := by omega
        conv_lhs => rw [hq_split, Finset.sum_range_add, Finset.sum_range_succ]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun i hi' => ?_
            simp [P', Finset.mem_range.mp hi']
          · simp [P']
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [P', show ¬(k + 1 + j < k) by omega, show ¬(k + 1 + j = k) by omega, ↓reduceIte]
          congr 1; omega
      have hR_sum : (∑ i ∈ Finset.range (q + 1), P.travel i) =
          (∑ i ∈ Finset.range k, P.travel i) + (P.travel k + P.travel (k + 1)) +
            (∑ j ∈ Finset.range (q - k - 1), P.travel (k + 2 + j)) := by
        have hq_split : q + 1 = k + 2 + (q - k - 1) := by omega
        conv_lhs => rw [hq_split, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      rw [hL, hR_sum]
  exact ⟨P', g', hv', hi', hact⟩

/-- Eliminate ALL hyperplane reflection steps from a formal closed path, preserving `Valid`,
`IdentityOnLines`, and `action`. -/
theorem strip_hyperplanes : ∀ (q : ℕ) (P : Path n) (g : Motion n),
    Valid q P → IdentityOnLines q P g →
    ∃ (q' : ℕ) (P' : Path n) (g' : Motion n),
      q' ≤ q ∧ Valid q' P' ∧ IdentityOnLines q' P' g' ∧ action q' P' g' = action q P g ∧
      (∀ i < q', ¬ IsHyperplaneStep P' i) := by
  intro q
  induction q with
  | zero =>
    intro P g hv hi
    exact ⟨0, P, g, le_rfl, hv, hi, rfl, fun i h0 => absurd h0 (Nat.not_lt_zero i)⟩
  | succ q ih =>
    intro P g hv hi
    by_cases hex : ∃ k < q + 1, IsHyperplaneStep P k
    · obtain ⟨k, hk, hplane⟩ := hex
      obtain ⟨P₁, g₁, hv₁, hi₁, hact₁⟩ := push_hyperplane hv hi hk hplane
      obtain ⟨q', P', g', hle, hv', hi', hact', hno⟩ := ih P₁ g₁ hv₁ hi₁
      exact ⟨q', P', g', hle.trans (Nat.le_succ q), hv', hi', hact'.trans hact₁, hno⟩
    · push Not at hex
      exact ⟨q + 1, P, g, le_rfl, hv, hi, rfl, hex⟩

/-- Cancel two consecutive reflections at the same contact (`P.p (k + 2) = P.p (k + 1)` and
`P.u (k + 2) = P.u k`), shortening the path by 2 while preserving `Valid`, `IdentityOnLines`,
and `action`. -/
theorem cancel_identical {q k : ℕ} {P : Path n} {g : Motion n}
    (hv : Valid (q + 2) P) (hi : IdentityOnLines (q + 2) P g)
    (hk : k + 1 < q + 2)
    (hp_eq : P.p (k + 2) = P.p (k + 1)) (hu_eq : P.u (k + 2) = P.u k) :
    ∃ P' : Path n, Valid q P' ∧ IdentityOnLines q P' g ∧ action q P' g = action (q + 2) P g := by
  have htr_zero : P.travel (k + 1) = 0 := by
    have hl := hv.line (k + 1) hk
    rw [hp_eq] at hl
    have hdot := congrArg (P.u (k + 1) ⬝ᵥ ·) hl
    rw [dotProduct_add, dotProduct_smul, hv.unit (k + 1) (by omega), smul_eq_mul, mul_one] at hdot
    linear_combination -hdot
  let P' : Path n := {
    p := fun i => if i ≤ k then P.p i else P.p (i + 2)
    u := fun i => if i < k then P.u i else P.u (i + 2)
    travel := fun i =>
      if i < k then P.travel i
      else if i = k then P.travel k + P.travel (k + 2)
      else P.travel (i + 2)
    graph := fun i => if i < k then P.graph i else P.graph (i + 2) }
  have hP'_u_k : P'.u k = P.u k := by simp [P', hu_eq]
  have hP'_u_le : ∀ i ≤ k, P'.u i = P.u i := fun i hik => by
    by_cases hlt : i < k
    · simp [P', hlt]
    · obtain rfl : i = k := by omega
      exact hP'_u_k
  have hv' : Valid q P' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hp0 : P'.p 0 = P.p 0 := by simp [P']
      have hu0 : P'.u 0 = P.u 0 := hP'_u_le 0 (Nat.zero_le k)
      rw [hp0, hu0]; exact hv.full
    · intro i hiq
      by_cases hlt : i < k
      · simp [P', hlt, hv.unit i (by omega)]
      · simp [P', hlt, hv.unit (i + 2) (by omega)]
    · intro i hiq
      by_cases hlt : i < k
      · simp only [P', hlt, show i + 1 ≤ k by omega, le_of_lt hlt, ↓reduceIte]
        exact hv.line i (by omega)
      · by_cases heq : i = k
        · subst i
          simp only [P', lt_irrefl, ↓reduceIte, le_refl, show ¬(k + 1 ≤ k) by omega]
          rw [hu_eq, hv.line (k + 2) (by omega), hp_eq, hv.line k (by omega), hu_eq, add_smul, add_assoc]
        · simp only [P', show ¬(i < k) by omega, show ¬(i = k) by omega,
            show ¬(i ≤ k) by omega, show ¬(i + 1 ≤ k) by omega, ↓reduceIte]
          exact hv.line (i + 2) (by omega)
    · intro i hiq
      by_cases hlt : i < k
      · simp only [P', hlt, show i + 1 ≤ k by omega, ↓reduceIte]
        exact hv.incidence i (by omega)
      · simp only [P', hlt, show ¬(i + 1 ≤ k) by omega, ↓reduceIte]
        exact hv.incidence (i + 2) (by omega)
    · intro i hiq
      by_cases hlt : i < k
      · simp only [P', hlt, show i + 1 ≤ k by omega, ↓reduceIte]
        exact hv.transverse i (by omega)
      · simp only [P', hlt, show ¬(i + 1 ≤ k) by omega, ↓reduceIte]
        exact hv.transverse (i + 2) (by omega)
    · intro i hiq
      by_cases hlt : i < k
      · simp only [P', hlt, show i + 1 ≤ k by omega, ↓reduceIte]
        rw [show (if i + 1 < k then P.u (i + 1) else P.u (i + 1 + 2)) = P.u (i + 1) from by
          by_cases h1 : i + 1 < k
          · simp [h1]
          · have h2 : i + 1 = k := by omega
            simp [h2, hu_eq]]
        exact hv.reflection i (by omega)
      · simp only [P', hlt, show ¬(i + 1 < k) by omega, show ¬(i + 1 ≤ k) by omega, ↓reduceIte]
        exact hv.reflection (i + 2) (by omega)
  have hi' : IdentityOnLines q P' g := by
    have hq_u : g.rotate (P'.u q) = P'.u 0 := by
      rw [hP'_u_le 0 (Nat.zero_le k)]
      simp only [P', show ¬(q < k) by omega, ↓reduceIte]
      exact hi.1
    refine ⟨hq_u, ?_⟩
    obtain ⟨s, hs⟩ := hi.2
    by_cases hqk : q = k
    · subst hqk
      refine ⟨s + P.travel q, ?_⟩
      rw [hP'_u_le 0 (Nat.zero_le q)]
      simp only [P', Nat.zero_le, le_refl, ↓reduceIte]
      have hl : P.p q = P.p (q + 2) + (-P.travel q) • P.u (q + 2) := by
        rw [hp_eq, hv.line q (by omega), hu_eq, neg_smul, add_neg_cancel_right]
      rw [hl, g.rotate_add, g.rotate_smul, hi.1, hs, add_smul, neg_smul]
      abel
    · refine ⟨s, ?_⟩
      rw [hP'_u_le 0 (Nat.zero_le k)]
      simp only [P', Nat.zero_le, show ¬(q ≤ k) by omega, ↓reduceIte]
      exact hs
  have hact : action q P' g = action (q + 2) P g := by
    obtain ⟨s, hs⟩ := hi.2
    have hact_orig := signed_action hv hi.1 hs
    by_cases hqk : q = k
    · subst hqk
      have hs' : P'.p 0 = g.rotate (P'.p q) + g.shift + (s + P.travel q) • P'.u 0 := by
        rw [hP'_u_le 0 (Nat.zero_le q)]
        simp only [P', Nat.zero_le, le_refl, ↓reduceIte]
        have hl : P.p q = P.p (q + 2) + (-P.travel q) • P.u (q + 2) := by
          rw [hp_eq, hv.line q (by omega), hu_eq, neg_smul, add_neg_cancel_right]
        rw [hl, g.rotate_add, g.rotate_smul, hi.1, hs, add_smul, neg_smul]
        abel
      rw [signed_action hv' hi'.1 hs', hact_orig, Finset.sum_range_succ, Finset.sum_range_succ, htr_zero]
      have hsum_eq : (∑ i ∈ Finset.range q, P'.travel i) = ∑ i ∈ Finset.range q, P.travel i := by
        refine Finset.sum_congr rfl fun i hi' => ?_
        simp [P', Finset.mem_range.mp hi']
      rw [hsum_eq]; ring
    · have hgt : k < q := by omega
      have hs' : P'.p 0 = g.rotate (P'.p q) + g.shift + s • P'.u 0 := by
        rw [hP'_u_le 0 (Nat.zero_le k)]
        simp only [P', Nat.zero_le, show ¬(q ≤ k) by omega, ↓reduceIte]
        exact hs
      rw [signed_action hv' hi'.1 hs', hact_orig]
      congr 1
      have hL : (∑ i ∈ Finset.range q, P'.travel i) =
          (∑ i ∈ Finset.range k, P.travel i) + (P.travel k + P.travel (k + 2)) +
            (∑ j ∈ Finset.range (q - k - 1), P.travel (k + 3 + j)) := by
        have hq_split : q = k + 1 + (q - k - 1) := by omega
        conv_lhs => rw [hq_split, Finset.sum_range_add, Finset.sum_range_succ]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun i hi' => ?_
            simp [P', Finset.mem_range.mp hi']
          · simp [P']
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [P', show ¬(k + 1 + j < k) by omega, show ¬(k + 1 + j = k) by omega, ↓reduceIte]
          congr 1; omega
      have hR_sum : (∑ i ∈ Finset.range (q + 2), P.travel i) =
          (∑ i ∈ Finset.range k, P.travel i) + (P.travel k + P.travel (k + 1) + P.travel (k + 2)) +
            (∑ j ∈ Finset.range (q - k - 1), P.travel (k + 3 + j)) := by
        have hq_split : q + 2 = k + 3 + (q - k - 1) := by omega
        conv_lhs => rw [hq_split, Finset.sum_range_add, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      rw [hL, hR_sum, htr_zero]; ring
  exact ⟨P', hv', hi', hact⟩

end PathOps

end Ivrii.Formal
