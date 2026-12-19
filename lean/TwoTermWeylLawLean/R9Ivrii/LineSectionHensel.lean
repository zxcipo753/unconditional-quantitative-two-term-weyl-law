module
public import TwoTermWeylLawLean.R9Ivrii.SeriesHensel
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.FieldTheory.Galois.Basic

/-! ## Power-series Hensel transposition & valuation engine (§5.1, §5.3, §9.1)

Provides three self-contained power-series tools over any char-0 field `E`:
1. `powerSeries_order_one_not_square`: a power series `Δ ∈ E[[u]]` with `constantCoeff Δ = 0`
   and `coeff 1 Δ ≠ 0` is NOT a square in `FractionRing (PowerSeries E)` (powers both the
   `S_e` transposition AND `signs_independent`);
2. `powerSeries_even_unit_involution`: under the sign-flip involution `negX : u ↦ -u` on
   `FractionRing (PowerSeries E)`, if `b₁` is a unit in `E[[u]]` and `v² = negX(b₁) * b₁`
   with `negX v = ±v`, then `negX v = v` (powers `two_sheet_even_val` in §5.3);
3. `galois_has_transposition_of_ordinary_tangent`: lifts `m - 2` simple roots via
   `NullArc.series_hensel`, extracts the irreducible ramified quadratic factor `Q` with
   `order (disc Q) = 1`, and restricts the involution of `AdjoinRoot (X² - Δ_Q)` to produce
   an exact transposition `σ ∈ Gal(N / K)` fixing `m - 2` roots and swapping `2` roots! -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ivrii.Formal

section OrderAndSignFlip

variable {E : Type} [Field E]

/-- Any power series `Δ ∈ E[[u]]` with `constantCoeff Δ = 0` and `coeff 1 Δ ≠ 0` has `order Δ = 1`. -/
theorem powerSeries_order_eq_one {Δ : PowerSeries E}
    (h0 : PowerSeries.constantCoeff Δ = 0) (h1 : PowerSeries.coeff 1 Δ ≠ 0) :
    Δ.order = 1 := by
  have hne : Δ ≠ 0 := fun h => h1 (by rw [h, map_zero])
  have hle : Δ.order ≤ 1 := PowerSeries.order_le 1 h1
  have hne0 : Δ.order ≠ 0 := by
    intro ho0
    have hc := PowerSeries.coeff_order hne
    rw [ho0, ENat.toNat_zero, PowerSeries.coeff_zero_eq_constantCoeff] at hc
    exact hc h0
  cases h : Δ.order with
  | top => exact absurd h (ne_of_lt (PowerSeries.order_finite_iff_ne_zero.mpr hne))
  | coe k =>
    rw [h] at hle hne0
    have hk1 : k ≤ 1 := ENat.natCast_le_natCast.mp hle
    have hk0 : k ≠ 0 := fun hz => hne0 (by simp [hz])
    have hkeq : k = 1 := by omega
    simp [hkeq]

/-- A power series `Δ ∈ E[[u]]` of order `1` (`coeff 0 = 0`, `coeff 1 ≠ 0`) is NOT a square in
`FractionRing (PowerSeries E)`. -/
theorem powerSeries_order_one_not_square {Δ : PowerSeries E}
    (h0 : PowerSeries.constantCoeff Δ = 0) (h1 : PowerSeries.coeff 1 Δ ≠ 0) :
    ¬ ∃ w : FractionRing (PowerSeries E), w ^ 2 = algebraMap (PowerSeries E) (FractionRing (PowerSeries E)) Δ := by
  rintro ⟨w, hw⟩
  obtain ⟨⟨p, ⟨q, hq⟩⟩, hval⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries E)) w
  have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hΔ0 : Δ ≠ 0 := fun h => h1 (by rw [h, map_zero])
  have hΔ_ord : Δ.order = 1 := powerSeries_order_eq_one h0 h1
  have hsq : q ^ 2 * Δ = p ^ 2 := by
    apply IsFractionRing.injective (PowerSeries E) (FractionRing (PowerSeries E))
    rw [map_mul, map_pow, map_pow, ← hw]
    have hwq : w * algebraMap (PowerSeries E) (FractionRing (PowerSeries E)) q =
        algebraMap (PowerSeries E) (FractionRing (PowerSeries E)) p := hval
    calc algebraMap (PowerSeries E) (FractionRing (PowerSeries E)) q ^ 2 * w ^ 2
        = (w * algebraMap (PowerSeries E) (FractionRing (PowerSeries E)) q) ^ 2 := by ring
      _ = algebraMap (PowerSeries E) (FractionRing (PowerSeries E)) p ^ 2 := by rw [hwq]
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp, zero_pow two_ne_zero] at hsq
    exact mul_ne_zero (pow_ne_zero 2 hq0) hΔ0 hsq
  have hord := congrArg PowerSeries.order hsq
  rw [sq, sq, PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_mul, hΔ_ord] at hord
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℕ∞) = q.order :=
    WithTop.ne_top_iff_exists.mp (PowerSeries.order_finite_iff_ne_zero.mpr hq0).ne
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℕ∞) = p.order :=
    WithTop.ne_top_iff_exists.mp (PowerSeries.order_finite_iff_ne_zero.mpr hp0).ne
  rw [← ha, ← hb] at hord
  have hnat : a + a + 1 = b + b := by exact_mod_cast hord
  omega

/-- The sign-flip involution `X ↦ -X` on `PowerSeries E`. -/
def powerSeriesNegX (E : Type) [Field E] : PowerSeries E ≃+* PowerSeries E :=
  { toFun := fun f => PowerSeries.mk fun k => (-1 : E) ^ k * PowerSeries.coeff k f
    invFun := fun f => PowerSeries.mk fun k => (-1 : E) ^ k * PowerSeries.coeff k f
    left_inv := fun f => by
      ext k
      simp only [PowerSeries.coeff_mk, ← mul_assoc, ← mul_pow, neg_mul, one_mul, neg_neg, one_pow, one_mul]
    right_inv := fun f => by
      ext k
      simp only [PowerSeries.coeff_mk, ← mul_assoc, ← mul_pow, neg_mul, one_mul, neg_neg, one_pow, one_mul]
    map_add' := fun f g => by
      ext k; simp only [PowerSeries.coeff_mk, map_add, mul_add]
    map_mul' := fun f g => by
      ext k
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun uv huv => ?_
      have hsum := Finset.mem_antidiagonal.mp huv
      rw [← hsum, pow_add]; ring }

@[simp] theorem powerSeriesNegX_coeff (f : PowerSeries E) (k : ℕ) :
    PowerSeries.coeff k (powerSeriesNegX E f) = (-1 : E) ^ k * PowerSeries.coeff k f := by
  change PowerSeries.coeff k (PowerSeries.mk fun m => (-1 : E) ^ m * PowerSeries.coeff m f) = _
  exact PowerSeries.coeff_mk k _

@[simp] theorem powerSeriesNegX_constantCoeff (f : PowerSeries E) :
    PowerSeries.constantCoeff (powerSeriesNegX E f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, powerSeriesNegX_coeff]
  simp

@[simp] theorem powerSeriesNegX_involutive (f : PowerSeries E) :
    powerSeriesNegX E (powerSeriesNegX E f) = f :=
  (powerSeriesNegX E).left_inv f

@[simp] theorem powerSeriesNegX_order (f : PowerSeries E) :
    (powerSeriesNegX E f).order = f.order := by
  by_cases hf : f = 0
  · simp [hf]
  · have hfn : powerSeriesNegX E f ≠ 0 := fun h => hf ((powerSeriesNegX E).injective (h.trans (map_zero _).symm))
    apply le_antisymm
    · have h3 : (powerSeriesNegX E f).order ≤ f.order.toNat :=
        PowerSeries.order_le f.order.toNat (by
          rw [powerSeriesNegX_coeff]
          exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : E) ≠ 0)))
            (PowerSeries.coeff_order hf))
      have hfin : f.order ≠ ⊤ := (PowerSeries.order_finite_iff_ne_zero.mpr hf).ne
      rwa [ENat.natCast_toNat hfin] at h3
    · have h1 := PowerSeries.coeff_order hfn
      rw [powerSeriesNegX_coeff] at h1
      have h2 : PowerSeries.coeff (powerSeriesNegX E f).order.toNat f ≠ 0 :=
        fun h0 => h1 (by rw [h0, mul_zero])
      have h3 := PowerSeries.order_le (powerSeriesNegX E f).order.toNat h2
      have hfin : (powerSeriesNegX E f).order ≠ ⊤ := (PowerSeries.order_finite_iff_ne_zero.mpr hfn).ne
      rwa [ENat.natCast_toNat hfin] at h3

/-- Lift `powerSeriesNegX E` to an involution on `FractionRing (PowerSeries E)`. -/
def laurentNegX (E : Type) [Field E] :
    FractionRing (PowerSeries E) ≃+* FractionRing (PowerSeries E) :=
  IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors (PowerSeries E))
    (T := nonZeroDivisors (PowerSeries E))
    (FractionRing (PowerSeries E)) (FractionRing (PowerSeries E))
    (powerSeriesNegX E) (by
      ext x
      simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
      constructor
      · rintro ⟨y, hy, rfl⟩ h0
        exact hy ((powerSeriesNegX E).injective (h0.trans (map_zero _).symm))
      · intro hx
        exact ⟨powerSeriesNegX E x, fun h0 => hx (by rw [← powerSeriesNegX_involutive x, h0, map_zero]),
          powerSeriesNegX_involutive x⟩)

theorem laurentNegX_algebraMap (f : PowerSeries E) :
    laurentNegX E (algebraMap (PowerSeries E) (FractionRing (PowerSeries E)) f) =
      algebraMap (PowerSeries E) (FractionRing (PowerSeries E)) (powerSeriesNegX E f) := by
  dsimp only [laurentNegX]
  exact IsLocalization.ringEquivOfRingEquiv_eq _ f

/-- Even-valuation sign-flip lemma (§5.3 `two_sheet_even_val`):
in char `0`, if `b₁ ∈ FractionRing (PowerSeries E)` is a unit in `PowerSeries E` (zero order,
nonzero constant term), and `v` satisfies `v² = laurentNegX b₁ * b₁` and `laurentNegX v = ±v`,
then `laurentNegX v = v`! -/
theorem powerSeries_even_unit_involution [CharZero E]
    {u_ps : PowerSeries E} (hu0 : PowerSeries.constantCoeff u_ps ≠ 0)
    {v : FractionRing (PowerSeries E)}
    (hv_sq : v ^ 2 = laurentNegX E (algebraMap (PowerSeries E) (FractionRing (PowerSeries E)) u_ps) *
      algebraMap (PowerSeries E) (FractionRing (PowerSeries E)) u_ps)
    (hv_pm : laurentNegX E v = v ∨ laurentNegX E v = -v) :
    laurentNegX E v = v := by
  rcases hv_pm with heq | hneg
  · exact heq
  · exfalso
    let ι := algebraMap (PowerSeries E) (FractionRing (PowerSeries E))
    obtain ⟨⟨p, ⟨q, hq⟩⟩, hval⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries E)) v
    have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
    have hu_ne : u_ps ≠ 0 := fun h => hu0 (by rw [h, map_zero])
    have hu_ord : u_ps.order = 0 := by
      have hle : u_ps.order ≤ 0 := PowerSeries.order_le 0 (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hu0)
      exact le_antisymm hle bot_le
    -- From `v² = ι (negX u_ps * u_ps)` and `v * ι q = ι p`, get `p² = q² * negX u_ps * u_ps`!
    have hsq : p ^ 2 = q ^ 2 * (powerSeriesNegX E u_ps * u_ps) := by
      apply IsFractionRing.injective (PowerSeries E) (FractionRing (PowerSeries E))
      rw [map_pow, map_mul, map_pow, map_mul, ← laurentNegX_algebraMap, ← hv_sq]
      have hvq : v * ι q = ι p := hval
      calc ι p ^ 2 = (v * ι q) ^ 2 := by rw [hvq]
        _ = ι q ^ 2 * v ^ 2 := by ring
    have hp0 : p ≠ 0 := by
      intro hp; rw [hp, zero_pow two_ne_zero] at hsq
      have hnu : powerSeriesNegX E u_ps ≠ 0 := fun h => hu_ne ((powerSeriesNegX E).injective (h.trans (map_zero _).symm))
      exact mul_ne_zero (pow_ne_zero 2 hq0) (mul_ne_zero hnu hu_ne) hsq.symm
    -- Orders of `p` and `q` are EQUAL!
    have hord_eq : p.order = q.order := by
      have hord := congrArg PowerSeries.order hsq
      rw [sq, sq, PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_mul,
        PowerSeries.order_mul, powerSeriesNegX_order, hu_ord, add_zero, add_zero] at hord
      obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℕ∞) = p.order :=
        WithTop.ne_top_iff_exists.mp (PowerSeries.order_finite_iff_ne_zero.mpr hp0).ne
      obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℕ∞) = q.order :=
        WithTop.ne_top_iff_exists.mp (PowerSeries.order_finite_iff_ne_zero.mpr hq0).ne
      rw [← ha, ← hb] at hord
      have hnat : a + a = b + b := by exact_mod_cast hord
      rw [← ha, ← hb]; exact_mod_cast (by omega : a = b)
    -- From `laurentNegX v = -v` and `v * ι q = ι p`, get `negX p * q = -(p * negX q)`!
    have hanti : powerSeriesNegX E p * q = -(p * powerSeriesNegX E q) := by
      apply IsFractionRing.injective (PowerSeries E) (FractionRing (PowerSeries E))
      rw [map_mul, map_neg, map_mul, ← laurentNegX_algebraMap, ← laurentNegX_algebraMap]
      have hvq : v * ι q = ι p := hval
      have hneg_vq : laurentNegX E (v * ι q) = laurentNegX E (ι p) := congrArg (laurentNegX E) hvq
      rw [map_mul, hneg] at hneg_vq
      calc laurentNegX E (ι p) * ι q = (-v * laurentNegX E (ι q)) * ι q := by rw [← hneg_vq]
        _ = -((v * ι q) * laurentNegX E (ι q)) := by ring
        _ = -(ι p * laurentNegX E (ι q)) := by rw [hvq]
    -- Compare the lowest-order coefficient (`2 * k`, where `k = q.order.toNat`) on BOTH sides of `hanti`!
    obtain ⟨k, hk_q'⟩ : ∃ k : ℕ, (k : ℕ∞) = q.order :=
      WithTop.ne_top_iff_exists.mp (PowerSeries.order_finite_iff_ne_zero.mpr hq0).ne
    have hk_q : q.order = k := hk_q'.symm
    have hk_p : p.order = k := hord_eq.trans hk_q
    have hp_lt : ∀ i < k, PowerSeries.coeff i p = 0 := fun i hi =>
      PowerSeries.coeff_of_lt_order i (by rw [hk_p]; exact_mod_cast hi)
    have hq_lt : ∀ i < k, PowerSeries.coeff i q = 0 := fun i hi =>
      PowerSeries.coeff_of_lt_order i (by rw [hk_q]; exact_mod_cast hi)
    have hp_k : PowerSeries.coeff k p ≠ 0 := by
      have := PowerSeries.coeff_order hp0; rwa [hk_p, ENat.toNat_natCast] at this
    have hq_k : PowerSeries.coeff k q ≠ 0 := by
      have := PowerSeries.coeff_order hq0; rwa [hk_q, ENat.toNat_natCast] at this
    have hc2k := congrArg (PowerSeries.coeff (k + k)) hanti
    rw [PowerSeries.coeff_mul, map_neg, PowerSeries.coeff_mul] at hc2k
    have hsum_single : ∀ (f g : PowerSeries E),
        (∀ i < k, PowerSeries.coeff i f = 0) → (∀ i < k, PowerSeries.coeff i g = 0) →
        (∑ uv ∈ Finset.antidiagonal (k + k), PowerSeries.coeff uv.1 f * PowerSeries.coeff uv.2 g) =
        PowerSeries.coeff k f * PowerSeries.coeff k g := fun f g hf hg => by
      rw [Finset.sum_eq_single (k, k)]
      · intro uv huv hne
        have hsum := Finset.mem_antidiagonal.mp huv
        by_cases h1 : uv.1 < k
        · rw [hf uv.1 h1, zero_mul]
        · have h2 : uv.2 < k := by
            rcases uv with ⟨u, w⟩
            have hne' : ¬ (u = k ∧ w = k) := fun ⟨hu, hw⟩ => hne (Prod.ext hu hw)
            dsimp only at hsum h1 ⊢; omega
          rw [hg uv.2 h2, mul_zero]
      · intro hnot; exact absurd ((Finset.mem_antidiagonal (a := (k, k))).mpr rfl) hnot
    have hnp_lt : ∀ i < k, PowerSeries.coeff i (powerSeriesNegX E p) = 0 := fun i hi => by
      rw [powerSeriesNegX_coeff, hp_lt i hi, mul_zero]
    have hnq_lt : ∀ i < k, PowerSeries.coeff i (powerSeriesNegX E q) = 0 := fun i hi => by
      rw [powerSeriesNegX_coeff, hq_lt i hi, mul_zero]
    rw [hsum_single _ _ hnp_lt hq_lt, hsum_single _ _ hp_lt hnq_lt,
      powerSeriesNegX_coeff, powerSeriesNegX_coeff] at hc2k
    have h2zero : (2 : E) * ((-1 : E) ^ k * PowerSeries.coeff k p * PowerSeries.coeff k q) = 0 := by
      linear_combination hc2k
    have hprod_ne : (-1 : E) ^ k * PowerSeries.coeff k p * PowerSeries.coeff k q ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num)) hp_k) hq_k
    exact mul_ne_zero (by norm_num : (2 : E) ≠ 0) hprod_ne h2zero

end OrderAndSignFlip

section HenselTransposition

variable {E : Type} [Field E] [CharZero E]

omit [CharZero E] in
/-- Lift a list of pairwise distinct simple roots of `p mod X` inductively via `NullArc.series_hensel`! -/
theorem powerSeries_hensel_lift_roots (ts : List E) (hnd : ts.Nodup) :
    ∀ (p : Polynomial (PowerSeries E)), p.Monic →
      (∀ t ∈ ts, (p.map PowerSeries.constantCoeff).eval t = 0 ∧
        (p.map PowerSeries.constantCoeff).derivative.eval t ≠ 0) →
      ∃ (rs : List (PowerSeries E)) (Q : Polynomial (PowerSeries E)),
        Q.Monic ∧
        rs.map PowerSeries.constantCoeff = ts ∧
        p = Q * (rs.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
  induction ts with
  | nil =>
    intro p hp _
    exact ⟨[], p, hp, rfl, by simp⟩
  | cons t₀ rest ih =>
    intro p hp hroots
    have hnd_cons := List.nodup_cons.mp hnd
    have ht₀ := hroots t₀ (List.mem_cons_self)
    have ht₀_eval : Polynomial.eval₂ PowerSeries.constantCoeff t₀ p = 0 := by
      rw [← Polynomial.eval_map]; exact ht₀.1
    have ht₀_deriv : Polynomial.eval₂ PowerSeries.constantCoeff t₀ (Polynomial.derivative p) ≠ 0 := by
      rw [← Polynomial.eval_map, ← Polynomial.derivative_map]; exact ht₀.2
    obtain ⟨r₀, hr₀_root, hr₀_c⟩ := NullArc.series_hensel hp ht₀_eval ht₀_deriv
    -- Divide `p` by the monic linear factor `X - C r₀`!
    let p' : Polynomial (PowerSeries E) := p /ₘ (Polynomial.X - Polynomial.C r₀)
    have hp_fac : p = (Polynomial.X - Polynomial.C r₀) * p' := by
      have hmod := Polynomial.modByMonic_add_div p (Polynomial.X - Polynomial.C r₀)
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hr₀_root, map_zero, zero_add] at hmod
      exact hmod.symm
    have hp'_monic : p'.Monic := by
      have h1 : ((Polynomial.X - Polynomial.C r₀) * p').Monic := hp_fac ▸ hp
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C r₀).leadingCoeff, one_mul] at h1
      exact h1
    have hp_map : p.map PowerSeries.constantCoeff =
        (Polynomial.X - Polynomial.C t₀) * (p'.map PowerSeries.constantCoeff) := by
      rw [hp_fac, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hr₀_c]
    -- Every `t ∈ rest` is distinct from `t₀`, hence STILL a simple root of `p' mod X`!
    have hrest_roots : ∀ t ∈ rest, (p'.map PowerSeries.constantCoeff).eval t = 0 ∧
        (p'.map PowerSeries.constantCoeff).derivative.eval t ≠ 0 := by
      intro t ht
      have hne : t ≠ t₀ := fun h => hnd_cons.1 (h ▸ ht)
      have hsub_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr hne
      have ht_p := hroots t (List.mem_cons_of_mem t₀ ht)
      have ht_eval' : (p'.map PowerSeries.constantCoeff).eval t = 0 := by
        have h1 := ht_p.1
        rw [hp_map, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
        exact (mul_eq_zero.mp h1).resolve_left hsub_ne
      refine ⟨ht_eval', ?_⟩
      intro hd0
      apply ht_p.2
      rw [hp_map, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ht_eval', hd0, mul_zero, add_zero]
    obtain ⟨rs_rest, Q, hQ_monic, hrs_map, hp'_eq⟩ := ih hnd_cons.2 p' hp'_monic hrest_roots
    refine ⟨r₀ :: rs_rest, Q, hQ_monic, by simp [hr₀_c, hrs_map], ?_⟩
    rw [hp_fac, hp'_eq, List.map_cons, List.prod_cons]
    ring

/-- Ordinary-tangent quadratic ramification over `PowerSeries E`:
if monic `p ∈ E[[u]][X]` has reduction `(X - C t₀)² * ∏_{t ∈ ts} (X - C t)` with `t₀ ∉ ts`,
`ts.Nodup`, and `coeff 1 (p.eval (C t₀)) ≠ 0`, then `p` factors as `Q * ∏ (X - C r_k)` where `Q`
is monic quadratic with `order (disc Q) = 1`, hence splits over the degree-2 field
`L = AdjoinRoot (X² - C Δ_Q)` over `FractionRing (PowerSeries E)` whose involution swaps the
two roots of `Q` and fixes all `r_k`! -/
theorem powerSeries_ordinary_tangent_split {p : Polynomial (PowerSeries E)} (hp : p.Monic)
    {t₀ : E} {ts : List E} (hnd : ts.Nodup) (ht₀_notin : t₀ ∉ ts)
    (hred : p.map PowerSeries.constantCoeff =
      (Polynomial.X - Polynomial.C t₀) ^ 2 * (ts.map (fun t => Polynomial.X - Polynomial.C t)).prod)
    (hord1 : PowerSeries.coeff 1 (p.eval (PowerSeries.C t₀)) ≠ 0) :
    let LaurentE := FractionRing (PowerSeries E)
    ∃ (Δ_Q : PowerSeries E),
      PowerSeries.constantCoeff Δ_Q = 0 ∧ PowerSeries.coeff 1 Δ_Q ≠ 0 ∧
      let ι := algebraMap (PowerSeries E) LaurentE
      Irreducible (Polynomial.X ^ 2 - Polynomial.C (ι Δ_Q)) ∧
      ∃ (rs : List (PowerSeries E)) (Q : Polynomial (PowerSeries E)),
        Q.Monic ∧ Q.natDegree = 2 ∧
        rs.map PowerSeries.constantCoeff = ts ∧
        p = Q * (rs.map (fun r => Polynomial.X - Polynomial.C r)).prod ∧
        (Q.coeff 1) ^ 2 - 4 * Q.coeff 0 = Δ_Q := by
  intro LaurentE
  -- Verify every `t ∈ ts` is a simple root of `p mod X`
  have hts_simple : ∀ t ∈ ts, (p.map PowerSeries.constantCoeff).eval t = 0 ∧
      (p.map PowerSeries.constantCoeff).derivative.eval t ≠ 0 := by
    intro t ht
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ht
    have hprod_split : ((l₁ ++ t :: l₂).map (fun s => Polynomial.X - Polynomial.C s)).prod =
        (Polynomial.X - Polynomial.C t) * ((l₁ ++ l₂).map (fun s => Polynomial.X - Polynomial.C s)).prod := by
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]; ring
    have hp_s : p.map PowerSeries.constantCoeff =
        (Polynomial.X - Polynomial.C t) *
          ((Polynomial.X - Polynomial.C t₀) ^ 2 * ((l₁ ++ l₂).map (fun s => Polynomial.X - Polynomial.C s)).prod) := by
      rw [hred, hprod_split]; ring
    constructor
    · rw [hp_s, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul]
    · rw [hp_s, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        zero_mul, add_zero, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hne0 : t - t₀ ≠ 0 := sub_ne_zero.mpr (fun h => ht₀_notin (by rw [← h]; simp))
      have hnd_app := List.nodup_append.mp hnd
      have hnd_cons := List.nodup_cons.mp hnd_app.2.1
      have hprod_ne : (((l₁ ++ l₂).map (fun s => Polynomial.X - Polynomial.C s)).prod).eval t ≠ 0 := by
        rw [Polynomial.eval_list_prod]
        apply List.prod_ne_zero
        intro hy
        obtain ⟨q, hq, hq0⟩ := List.mem_map.mp hy
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
        subst hq0
        rcases List.mem_append.mp hs with hs1 | hs2
        · exact hnd_app.2.2 t hs1 t List.mem_cons_self rfl
        · exact hnd_cons.1 hs2
      exact mul_ne_zero (pow_ne_zero 2 hne0) hprod_ne
  obtain ⟨rs, Q, hQ_monic, hrs_map, hp_fac⟩ := powerSeries_hensel_lift_roots ts hnd p hp hts_simple
  -- Reduce `hp_fac` mod `X`: since `∏ (X - C t)` is nonzero, `Q mod X = (X - C t₀)^2`!
  have hQ_red : Q.map PowerSeries.constantCoeff = (Polynomial.X - Polynomial.C t₀) ^ 2 := by
    have h1 := congrArg (Polynomial.map PowerSeries.constantCoeff) hp_fac
    rw [hred, Polynomial.map_mul, Polynomial.map_list_prod] at h1
    have hprod_map : ((rs.map (fun r => Polynomial.X - Polynomial.C r)).map
        (Polynomial.map PowerSeries.constantCoeff)) =
        ts.map (fun t => Polynomial.X - Polynomial.C t) := by
      rw [← hrs_map, List.map_map, List.map_map]
      congr 1; funext r; simp
    rw [hprod_map] at h1
    have hprod_ne : (ts.map (fun t => Polynomial.X - Polynomial.C t)).prod ≠ 0 :=
      List.prod_ne_zero fun h0 => by
        obtain ⟨t, _, ht⟩ := List.mem_map.mp h0
        exact Polynomial.X_sub_C_ne_zero t ht
    exact mul_right_cancel₀ hprod_ne h1.symm
  have hQ_deg : Q.natDegree = 2 := by
    have h1 := congrArg Polynomial.natDegree hQ_red
    have h2 : (Q.map PowerSeries.constantCoeff).natDegree = Q.natDegree :=
      hQ_monic.natDegree_map PowerSeries.constantCoeff
    rw [h2, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at h1
    omega
  -- Write `Q = X² + C b * X + C c` and verify `Δ_Q = b² - 4 c` has `coeff 0 = 0`, `coeff 1 ≠ 0`!
  let b : PowerSeries E := Q.coeff 1
  let c : PowerSeries E := Q.coeff 0
  let Δ_Q : PowerSeries E := b ^ 2 - 4 * c
  have hQ_eq : Q = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    match k with
    | 0 => simp [c]
    | 1 => simp [b]
    | 2 =>
      have hlc : Q.coeff 2 = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
      simp [hlc]
    | k + 3 =>
      have h0 : Q.coeff (k + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
  have hb0 : PowerSeries.constantCoeff b = -(2 * t₀) := by
    have h2 : ((Polynomial.X - Polynomial.C t₀) ^ 2 : Polynomial E).coeff 1 = -(2 * t₀) := by
      have hexp : (Polynomial.X - Polynomial.C t₀) ^ 2 =
          Polynomial.X ^ 2 + Polynomial.C (-(2 * t₀)) * Polynomial.X + Polynomial.C (t₀ ^ 2) := by
        rw [map_neg, map_mul, map_ofNat, map_pow]; ring
      rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      simp
    have h3 := congrArg (fun q : Polynomial E => q.coeff 1) hQ_red
    rw [Polynomial.coeff_map, h2] at h3
    exact h3
  have hc0 : PowerSeries.constantCoeff c = t₀ ^ 2 := by
    have h2 : ((Polynomial.X - Polynomial.C t₀) ^ 2 : Polynomial E).coeff 0 = t₀ ^ 2 := by
      have hexp : (Polynomial.X - Polynomial.C t₀) ^ 2 =
          Polynomial.X ^ 2 + Polynomial.C (-(2 * t₀)) * Polynomial.X + Polynomial.C (t₀ ^ 2) := by
        rw [map_neg, map_mul, map_ofNat, map_pow]; ring
      rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      simp
    have h3 := congrArg (fun q : Polynomial E => q.coeff 0) hQ_red
    rw [Polynomial.coeff_map, h2] at h3
    exact h3
  have hΔ_c0 : PowerSeries.constantCoeff Δ_Q = 0 := by
    simp only [Δ_Q, map_sub, map_pow, map_mul, map_ofNat, hb0, hc0]; ring
  -- Compute `coeff 1 (Q.eval (C t₀)) ≠ 0` from `hord1`!
  have hQ_eval_c0 : PowerSeries.constantCoeff (Q.eval (PowerSeries.C t₀)) = 0 := by
    rw [hQ_eq]; simp [hb0, hc0]; ring
  have hQ_eval_c1 : PowerSeries.coeff 1 (Q.eval (PowerSeries.C t₀)) ≠ 0 := by
    intro hQ1
    apply hord1
    rw [hp_fac, Polynomial.eval_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff,
      hQ_eval_c0, hQ1, zero_mul, zero_mul, add_zero]
  have hΔ_c1 : PowerSeries.coeff 1 Δ_Q ≠ 0 := by
    -- Identity: `Δ_Q = (b + 2 * C t₀)^2 - 4 * Q.eval (C t₀)`!
    let u : PowerSeries E := b + 2 * PowerSeries.C t₀
    have hu0 : PowerSeries.constantCoeff u = 0 := by
      simp only [u, map_add, map_mul, map_ofNat, hb0, PowerSeries.constantCoeff_C]; ring
    have hΔ_id : Δ_Q = u ^ 2 - 4 * Q.eval (PowerSeries.C t₀) := by
      have hQe : Q.eval (PowerSeries.C t₀) = PowerSeries.C t₀ ^ 2 + b * PowerSeries.C t₀ + c := by
        rw [hQ_eq]; simp
      rw [hQe]; dsimp only [Δ_Q, u]; ring
    have hu2_c1 : PowerSeries.coeff 1 (u ^ 2) = 0 := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff, hu0, zero_mul, mul_zero, add_zero]
    rw [hΔ_id, map_sub, hu2_c1, zero_sub, show (4 : PowerSeries E) = PowerSeries.C 4 from rfl,
      PowerSeries.coeff_C_mul]
    exact neg_ne_zero.mpr (mul_ne_zero (by norm_num : (4 : E) ≠ 0) hQ_eval_c1)
  -- Hence `X^2 - C (ι Δ_Q)` is irreducible over `LaurentE`!
  have hirred_sq : Irreducible (Polynomial.X ^ 2 - Polynomial.C (algebraMap (PowerSeries E) LaurentE Δ_Q)) := by
    let α := algebraMap (PowerSeries E) LaurentE Δ_Q
    have hdeg2 : (Polynomial.X ^ 2 - Polynomial.C α).natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 : Polynomial LaurentE).natDegree = 2 := by simp
      have h2 : (Polynomial.C α : Polynomial LaurentE).natDegree < (Polynomial.X ^ 2 : Polynomial LaurentE).natDegree := by
        rw [Polynomial.natDegree_C, h1]; decide
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, h1]
    have hnu : ¬ IsUnit (Polynomial.X ^ 2 - Polynomial.C α) := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    refine ⟨hnu, fun f g hfg => ?_⟩
    by_contra hnot; push Not at hnot
    obtain ⟨hf_nu, hg_nu⟩ := hnot
    have hf0 : f ≠ 0 := fun h => by rw [h, zero_mul] at hfg; rw [hfg, Polynomial.natDegree_zero] at hdeg2; omega
    have hg0 : g ≠ 0 := fun h => by rw [h, mul_zero] at hfg; rw [hfg, Polynomial.natDegree_zero] at hdeg2; omega
    have hf_deg : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 =>
      hf_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hf0, h0]; rfl))
    have hg_deg : 1 ≤ g.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 =>
      hg_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hg0, h0]; rfl))
    have hsum := congrArg Polynomial.natDegree hfg
    rw [hdeg2, Polynomial.natDegree_mul hf0 hg0] at hsum
    have hf1 : f.natDegree = 1 := by omega
    let r : LaurentE := -(f.coeff 0) / f.coeff 1
    have hf_c1 : f.coeff 1 ≠ 0 := by rw [← hf1]; exact Polynomial.leadingCoeff_ne_zero.mpr hf0
    have hf_root : f.eval r = 0 := by
      have hf_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hf1.le
      rw [hf_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C]
      dsimp only [r]; rw [mul_div_cancel₀ _ hf_c1]; ring
    have hsq_root : r ^ 2 = α := by
      have h1 := congrArg (Polynomial.eval r) hfg
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_mul, hf_root, zero_mul] at h1
      exact sub_eq_zero.mp h1
    exact powerSeries_order_one_not_square hΔ_c0 hΔ_c1 ⟨r, hsq_root⟩
  exact ⟨Δ_Q, hΔ_c0, hΔ_c1, hirred_sq, rs, Q, hQ_monic, hQ_deg, hrs_map, hp_fac, rfl⟩

/-- **Main Transposition Extraction Theorem (§5.1, §9.1)**:
if a separable polynomial `f ∈ K[X]` (degree `m ≥ 2`, splitting field `N / K` with distinct roots
`x : Fin m → N`) pulls back via a field embedding `emb : K →+* FractionRing (PowerSeries E)`
to a scalar multiple of a monic `p ∈ E[[u]][X]` satisfying `powerSeries_ordinary_tangent_split`,
then `Gal(N / K)` contains a **transposition** swapping two distinct roots `x i₀ ↔ x j₀` and
fixing all other `m - 2` roots! -/
theorem galois_has_transposition_of_ordinary_tangent {K N : Type} [Field K] [CharZero K]
    [Field N] [Algebra K N] {m : ℕ} {f : Polynomial K} (_hm : 2 ≤ m) (hf0 : f ≠ 0)
    {x : Fin m → N} (hx_inj : Function.Injective x)
    (hsplit : f.map (algebraMap K N) = Polynomial.C (algebraMap K N f.leadingCoeff) *
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (x i)))
    (hgen : Algebra.adjoin K (Set.range x) = ⊤)
    (emb : K →+* FractionRing (PowerSeries E))
    {p : Polynomial (PowerSeries E)} (hp : p.Monic)
    {t₀ : E} {ts : List E} (hnd : ts.Nodup) (ht₀_notin : t₀ ∉ ts)
    (hred : p.map PowerSeries.constantCoeff =
      (Polynomial.X - Polynomial.C t₀) ^ 2 * (ts.map (fun t => Polynomial.X - Polynomial.C t)).prod)
    (hord1 : PowerSeries.coeff 1 (p.eval (PowerSeries.C t₀)) ≠ 0)
    (hpull : f.map emb = Polynomial.C (emb f.leadingCoeff) *
      p.map (algebraMap (PowerSeries E) (FractionRing (PowerSeries E)))) :
    ∃ (σ : N ≃ₐ[K] N) (i₀ j₀ : Fin m), i₀ ≠ j₀ ∧
      σ (x i₀) = x j₀ ∧ σ (x j₀) = x i₀ ∧
      ∀ k : Fin m, k ≠ i₀ → k ≠ j₀ → σ (x k) = x k := by
  let LaurentE := FractionRing (PowerSeries E)
  let ι := algebraMap (PowerSeries E) LaurentE
  obtain ⟨Δ_Q, hΔ0, hΔ1, hirred_sq, rs, Q, hQ_monic, hQ_deg, hrs_map, hp_fac, hΔ_eq⟩ :=
    powerSeries_ordinary_tangent_split hp hnd ht₀_notin hred hord1
  have hΔ_ne : Δ_Q ≠ 0 := fun h => hΔ1 (by rw [h, map_zero])
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (ι Δ_Q))) := ⟨hirred_sq⟩
  let L := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (ι Δ_Q))
  let α : L := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (ι Δ_Q))
  have hα_sq : α ^ 2 = algebraMap LaurentE L (ι Δ_Q) := by
    have h0 := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (ι Δ_Q))
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at h0
    exact sub_eq_zero.mp h0
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hα_sq
    have h1 : ι Δ_Q = 0 := (algebraMap LaurentE L).injective (hα_sq.symm.trans (map_zero _).symm)
    exact hΔ_ne (IsFractionRing.injective (PowerSeries E) LaurentE (h1.trans (map_zero _).symm))
  -- Define the nontrivial `LaurentE`-automorphism `τ : L ≃ₐ[LaurentE] L` sending `α ↦ -α`!
  let τ_hom : L →ₐ[LaurentE] L := AdjoinRoot.liftAlgHom _ (Algebra.ofId LaurentE L) (-α) (by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, neg_pow_two]
    exact sub_eq_zero.mpr hα_sq)
  have hτ_α : τ_hom α = -α := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hτ_inv : τ_hom.comp τ_hom = AlgHom.id LaurentE L := by
    apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply]
    change τ_hom (τ_hom α) = α
    rw [hτ_α, map_neg, hτ_α, neg_neg]
  let τ : L ≃ₐ[LaurentE] L := AlgEquiv.ofAlgHom τ_hom τ_hom hτ_inv hτ_inv
  have hτ_apply_α : τ α = -α := hτ_α
  -- View `L` as a `K`-algebra via `embL := (algebraMap LaurentE L).comp emb`
  let embL : K →+* L := (algebraMap LaurentE L).comp emb
  let _ : Algebra K L := RingHom.toAlgebra embL
  -- Factor `Q` over `L` into `(X - r₀) * (X - r₁)` where `τ r₀ = r₁`, `τ r₁ = r₀`, `r₀ ≠ r₁`!
  let bL : L := algebraMap LaurentE L (ι (Q.coeff 1))
  let cL : L := algebraMap LaurentE L (ι (Q.coeff 0))
  let r₀ : L := (-bL + α) / 2
  let r₁ : L := (-bL - α) / 2
  have h2L : (2 : L) ≠ 0 := by
    intro h0
    have h1 : (2 : LaurentE) = 0 := (algebraMap LaurentE L).injective (by rw [map_ofNat, map_zero]; exact h0)
    have h2 : (2 : PowerSeries E) = 0 := IsFractionRing.injective (PowerSeries E) LaurentE (by rw [map_ofNat, map_zero]; exact h1)
    have h3 := congrArg PowerSeries.constantCoeff h2
    rw [map_ofNat, map_zero] at h3
    exact two_ne_zero h3
  have hr01_ne : r₀ ≠ r₁ := by
    intro heq
    have h1 : (-bL + α) = (-bL - α) := by
      have := congrArg (· * (2 : L)) heq
      rwa [div_mul_cancel₀ _ h2L, div_mul_cancel₀ _ h2L] at this
    have h2 : (2 : L) * α = 0 := by linear_combination h1
    exact mul_ne_zero h2L hα_ne h2
  have hτ_r0 : τ r₀ = r₁ := by
    dsimp only [r₀, r₁]
    rw [map_div₀, map_add, map_neg, map_ofNat, hτ_apply_α]
    dsimp only [bL]; rw [τ.commutes]; ring
  have hτ_r1 : τ r₁ = r₀ := by
    dsimp only [r₀, r₁]
    rw [map_div₀, map_sub, map_neg, map_ofNat, hτ_apply_α]
    dsimp only [bL]; rw [τ.commutes]; ring
  have hQ_L : Q.map ((algebraMap LaurentE L).comp ι) = (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) := by
    have hQ_eq : Q = Polynomial.X ^ 2 + Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) := by
      ext k
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]
      match k with
      | 0 => simp
      | 1 => simp
      | 2 => have hlc : Q.coeff 2 = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
             simp [hlc]
      | k + 3 => have h0 : Q.coeff (k + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                 simp [h0]
    rw [hQ_eq, Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_C]
    change Polynomial.X ^ 2 + Polynomial.C bL * Polynomial.X + Polynomial.C cL = _
    have hsum : r₀ + r₁ = -bL := by
      dsimp only [r₀, r₁]
      rw [← add_div]
      calc (-bL + α + (-bL - α)) / 2 = (-bL * 2) / 2 := by ring
        _ = -bL := mul_div_cancel_right₀ (-bL) h2L
    have hprod : r₀ * r₁ = cL := by
      have hΔL : bL ^ 2 - 4 * cL = α ^ 2 := by
        rw [hα_sq]
        have h1 := congrArg (fun x => algebraMap LaurentE L (ι x)) hΔ_eq
        simpa [bL, cL, map_ofNat] using h1
      dsimp only [r₀, r₁]
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h2L h2L)]
      linear_combination hΔL
    calc Polynomial.X ^ 2 + Polynomial.C bL * Polynomial.X + Polynomial.C cL
        = Polynomial.X ^ 2 - Polynomial.C (r₀ + r₁) * Polynomial.X + Polynomial.C (r₀ * r₁) := by
          rw [hsum, map_neg, hprod]; ring
      _ = (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) := by
          rw [map_add, map_mul]; ring
  -- Hence `f.map embL` splits completely in `L`!
  have hf_L : f.map embL = Polynomial.C (embL f.leadingCoeff) *
      ((Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
        (rs.map (fun r => Polynomial.X - Polynomial.C (algebraMap LaurentE L (ι r)))).prod) := by
    have h1 := congrArg (Polynomial.map (algebraMap LaurentE L)) hpull
    rw [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hp_fac,
      Polynomial.map_mul, hQ_L, Polynomial.map_list_prod] at h1
    rw [h1]
    congr 2
    rw [List.map_map]
    congr 1; congr 1; funext r
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.comp_apply]
    rfl
  -- Show `N` is a splitting field of `f` over `K`, and embed `j : N →ₐ[K] L` via `IsSplittingField.lift`!
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hroots_N : (f.map (algebraMap K N)).roots = (Finset.univ.val.map x) := by
    rw [hsplit]
    have hlcN : algebraMap K N f.leadingCoeff ≠ 0 := fun h0 =>
      hlc_ne ((algebraMap K N).injective (h0.trans (map_zero _).symm))
    have hprod_ne : (∏ i : Fin m, (Polynomial.X - Polynomial.C (x i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (x i)
    rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hlcN) hprod_ne),
      Polynomial.roots_C, zero_add, Polynomial.roots_prod _ _ hprod_ne]
    simp [Polynomial.roots_X_sub_C]
  have hsplits_N : (f.map (algebraMap K N)).Splits := by
    rw [hsplit]
    exact (Polynomial.Splits.C _).mul (Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C _)
  have hrootSet_N : f.rootSet N = Set.range x := by
    ext y
    rw [Polynomial.mem_rootSet_of_ne hf0]
    change Polynomial.aeval y f = 0 ↔ y ∈ Set.range x
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hsplit, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod]
    have hlcN : algebraMap K N f.leadingCoeff ≠ 0 := fun h0 =>
      hlc_ne ((algebraMap K N).injective (h0.trans (map_zero _).symm))
    simp only [mul_eq_zero, hlcN, false_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  have hISF : Polynomial.IsSplittingField K N f :=
    { splits' := hsplits_N
      adjoin_rootSet' := by rw [hrootSet_N]; exact hgen }
  have hsplits_L : (f.map embL).Splits := by
    rw [hf_L]
    refine (Polynomial.Splits.C _).mul (((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul ?_)
    exact Polynomial.Splits.listProd fun q hq => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
      exact Polynomial.Splits.X_sub_C _
  let j : N →ₐ[K] L := Polynomial.IsSplittingField.lift N f hsplits_L
  -- Compare roots of `f.map embL` via `j` vs `r₀, r₁, rs`!
  have hj_prod : (∏ i : Fin m, (Polynomial.X - Polynomial.C (j (x i)))) =
      (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
        (rs.map (fun r => Polynomial.X - Polynomial.C (algebraMap LaurentE L (ι r)))).prod := by
    have h1 := congrArg (Polynomial.map j.toRingHom) hsplit
    rw [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod] at h1
    have hcomp : j.toRingHom.comp (algebraMap K N) = embL := by
      ext a; exact j.commutes a
    rw [hcomp, hf_L] at h1
    have hj_lc : j.toRingHom (algebraMap K N f.leadingCoeff) = embL f.leadingCoeff := j.commutes f.leadingCoeff
    rw [hj_lc] at h1
    have hlcL : embL f.leadingCoeff ≠ 0 := fun h0 =>
      hlc_ne (embL.injective (h0.trans (map_zero _).symm))
    have h2 := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hlcL) h1.symm
    convert h2 using 1
    refine Finset.prod_congr rfl fun i _ => by simp
  -- Every root of RHS lies in `Set.range (j ∘ x)` and vice versa!
  have hmem_range_iff : ∀ y : L, y ∈ Set.range (j ∘ x) ↔
      y = r₀ ∨ y = r₁ ∨ ∃ r ∈ rs, y = algebraMap LaurentE L (ι r) := by
    intro y
    have hev := congrArg (Polynomial.eval y) hj_prod
    rw [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_list_prod] at hev
    have hL : (∏ i : Fin m, (Polynomial.X - Polynomial.C (j (x i))).eval y = 0) ↔ y ∈ Set.range (j ∘ x) := by
      rw [Finset.prod_eq_zero_iff]
      constructor
      · rintro ⟨i, _, hi⟩
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
        exact ⟨i, hi.symm⟩
      · rintro ⟨i, hi⟩
        refine ⟨i, Finset.mem_univ i, ?_⟩
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
        exact hi.symm
    have hR : ((Polynomial.X - Polynomial.C r₀).eval y * (Polynomial.X - Polynomial.C r₁).eval y *
        ((rs.map (fun r => Polynomial.X - Polynomial.C (algebraMap LaurentE L (ι r)))).map (Polynomial.eval y)).prod = 0) ↔
        y = r₀ ∨ y = r₁ ∨ ∃ r ∈ rs, y = algebraMap LaurentE L (ι r) := by
      simp only [mul_eq_zero, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
      rw [List.prod_eq_zero_iff]
      constructor
      · rintro ((h0 | h1) | hmem)
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · obtain ⟨q, hq, hy⟩ := List.mem_map.mp hmem
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hy
          exact Or.inr (Or.inr ⟨r, hr, hy⟩)
      · rintro (h0 | h1 | ⟨r, hr, hy⟩)
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr h1)
        · right
          exact List.mem_map.mpr ⟨Polynomial.X - Polynomial.C (algebraMap LaurentE L (ι r)),
            List.mem_map.mpr ⟨r, hr, rfl⟩,
            by simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]; exact hy⟩
    rw [← hL, hev, hR]
  obtain ⟨i₀, hi₀⟩ := (hmem_range_iff r₀).mpr (Or.inl rfl)
  obtain ⟨j₀, hj₀⟩ := (hmem_range_iff r₁).mpr (Or.inr (Or.inl rfl))
  have hij_ne : i₀ ≠ j₀ := fun h => hr01_ne (by rw [← hi₀, ← hj₀, h])
  have hτ_on_x : ∀ k : Fin m, τ (j (x k)) =
      if k = i₀ then j (x j₀) else if k = j₀ then j (x i₀) else j (x k) := by
    intro k
    by_cases hki : k = i₀
    · subst hki; simp only [↓reduceIte]; exact (congrArg τ hi₀).trans (hτ_r0.trans hj₀.symm)
    · by_cases hkj : k = j₀
      · subst hkj; simp only [hki, ↓reduceIte]; exact (congrArg τ hj₀).trans (hτ_r1.trans hi₀.symm)
      · simp only [hki, hkj, ↓reduceIte]
        rcases (hmem_range_iff (j (x k))).mp ⟨k, rfl⟩ with h0 | h1 | ⟨r, _, hr⟩
        · exact absurd (hx_inj (j.injective (h0.trans hi₀.symm))) hki
        · exact absurd (hx_inj (j.injective (h1.trans hj₀.symm))) hkj
        · rw [hr]; exact τ.commutes (ι r)
  -- `τ` preserves `j.range` (generated over `K` by `Set.range (j ∘ x)`) and fixes `K`!
  let τK : L ≃ₐ[K] L :=
    AlgEquiv.ofCommutes τ.toRingEquiv (fun a => by
        change τ (algebraMap LaurentE L (emb a)) = algebraMap LaurentE L (emb a)
        exact τ.commutes (emb a))
  have hτ_mem : ∀ z : N, τK (j z) ∈ j.range := by
    have hle : Algebra.adjoin K (Set.range x) ≤
        (j.range.comap (τK.toAlgHom.comp j)) := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      change τ (j (x k)) ∈ j.range
      rw [hτ_on_x k]
      split_ifs
      · exact ⟨x j₀, rfl⟩
      · exact ⟨x i₀, rfl⟩
      · exact ⟨x k, rfl⟩
    intro z
    have hz : z ∈ Algebra.adjoin K (Set.range x) := hgen.symm ▸ Algebra.mem_top
    exact hle hz
  let eRange : N ≃ₐ[K] j.range := AlgEquiv.ofInjective j j.injective
  let σ_hom : N →ₐ[K] N :=
    eRange.symm.toAlgHom.comp
      { toFun := fun z => ⟨τK (j z), hτ_mem z⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b => Subtype.ext (by simp)
        commutes' := fun a => Subtype.ext (by
          change τK (j (algebraMap K N a)) = algebraMap K L a
          rw [j.commutes, τK.commutes]) }
  have hj_σ : ∀ z : N, j (σ_hom z) = τ (j z) := fun z => by
    have h1 := congrArg Subtype.val (eRange.apply_symm_apply ⟨τK (j z), hτ_mem z⟩)
    exact h1
  have hσ_inv : σ_hom.comp σ_hom = AlgHom.id K N := by
    ext z
    apply j.injective
    change j (σ_hom (σ_hom z)) = j z
    rw [hj_σ, hj_σ]
    exact congrFun (congrArg DFunLike.coe hτ_inv) (j z)
  let σ : N ≃ₐ[K] N := AlgEquiv.ofAlgHom σ_hom σ_hom hσ_inv hσ_inv
  refine ⟨σ, i₀, j₀, hij_ne, ?_, ?_, ?_⟩
  · apply j.injective; change j (σ_hom (x i₀)) = j (x j₀); rw [hj_σ, hτ_on_x i₀]; simp
  · apply j.injective; change j (σ_hom (x j₀)) = j (x i₀); rw [hj_σ, hτ_on_x j₀]; simp [Ne.symm hij_ne]
  · intro k hki hkj
    apply j.injective; change j (σ_hom (x k)) = j (x k); rw [hj_σ, hτ_on_x k]; simp [hki, hkj]

end HenselTransposition

end Ivrii.Formal
