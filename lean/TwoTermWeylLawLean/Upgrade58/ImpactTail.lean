module

public import TwoTermWeylLawLean.Upgrade58.ImpactDensity

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace Weyl.Upgrade58
open Impact Charge Collar

variable {d : ℕ} {Ω : Set (V d)} {c b : ℝ}

def thresholdRate (D : ℝ) (k : ℕ) : ℝ := D * ((k:ℝ)+2)^2 * 2^k

theorem scale_rate (hc : 0 < c) (k : ℕ) :
    (k:ℝ) * scaleCost c k + 2 * 4 ^ k ≤ thresholdRate (2/c + 2) k ^ 2 := by
  let x := (k:ℝ)+2
  have hx : 1 ≤ x := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hy : 2 ≤ 2/c + 2 := by linarith [show (0:ℝ) < 2/c by positivity]
  have hy' : (2/c)^2 ≤ (2/c + 2)^2 := by gcongr; linarith
  have h₁ : (k:ℝ) * (2/c)^2 * x^2 ≤ (2/c + 2)^2 * ((k:ℝ) * x^2) := by
    rw [mul_assoc,mul_left_comm]
    gcongr
  have h₂ : (k:ℝ)*x^2 + 1 ≤ (x^2)^2 := by
    have hx' : (k:ℝ)+1 ≤ x^2 := by unfold x; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hx' (sq_nonneg x)]
  have hh : (k:ℝ)*(2/c)^2*x^2 + 2 ≤ (2/c + 2)^2 * (x^2)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (2/c + 2))]
  have he : scaleCost c k = (2/c)^2*x^2*4^k := by
    unfold scaleCost width x
    rw [inv_pow,show (4:ℝ)^k = (2^k : ℝ)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
    field_simp
  rw [he]
  unfold thresholdRate
  convert mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 4^k) using 1
  · ring
  · unfold x
    rw [show (4:ℝ)^k = (2^k : ℝ)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
    ring

theorem count_le_amount {z : State d} {o : Orbit d} (hΩ : Domain Ω) (ho : Regular Ω z o)
    (n : ℕ) : (n:ℝ) ≤ amount Ω o n := by
  simpa [amount] using (Finset.sum_le_sum (s := Finset.range n)
    (f := fun _ => (1:ℝ)) (g := fun i : ℕ => weight (alpha Ω o (i+1)))
    fun i _ => weight_ge (alpha_range hΩ ho _))

/-- Exceptional set at one dyadic count threshold, simultaneously for all
durations and every representative of a regular orbit. -/
theorem impact_tail (hΩ : Domain Ω) (hb₀ : 4 ≤ b) (hb₁ : b < 8) :
    ∃ D A : ℝ, 1 ≤ D ∧ 0 ≤ A ∧ ∃ E : ℕ → Set (State d),
      (∀ k, MeasurableSet (E k)) ∧ (∀ k, b^k * (liouville Ω).real (E k) ≤ A) ∧
      ∀ᵐ z ∂liouville Ω, ∀ k, z ∉ E k → ∀ o, Regular Ω z o →
        ∀ T : ℝ, 0 ≤ T → ∀ n : ℕ, o.t n ≤ T → (n:ℝ)/(T+1) ≤ thresholdRate D k := by
  obtain ⟨r,C,M,h⟩ := uniform hΩ
  obtain ⟨c,hc,hc',hsp⟩ := spacing hΩ h
  obtain ⟨A,hA,ha⟩ := maximal_bill hΩ (grazing_measurable Ω r C c b)
    (grazing_integral hΩ h hc hb₀ hb₁)
  have hb : 0 < b := by linarith
  choose E hE hm he using fun k : ℕ => ha (b^k) (by positivity)
  refine ⟨2/c + 2,A,by linarith [show (0:ℝ) < 2/c by positivity],hA,E,hE,hm,?_⟩
  filter_upwards [ae_all_iff.mpr he] with z hz
  intro k hk o ho T ht n hn
  have hs := bill_split hΩ hc hb₀ k z ht (hz k hk T ht)
  have hp := path_cost hΩ h hc hc' ho (hsp z o ho) n hn
  have hh := hp.trans (mul_le_mul_right hs _)
  rw [← ENNReal.ofReal_mul (by positivity)] at hh
  have hx := (ENNReal.ofReal_le_ofReal_iff (by unfold scaleCost; positivity)).mp hh
  rw [div_le_iff₀ (by positivity)]
  refine (count_le_amount hΩ ho n).trans (le_of_sq_le_sq ?_ (by unfold thresholdRate; positivity))
  refine hx.trans ?_
  rw [mul_pow]
  convert mul_le_mul_of_nonneg_right (scale_rate hc k) (sq_nonneg (T+1)) using 1
  ring

end Weyl.Upgrade58
