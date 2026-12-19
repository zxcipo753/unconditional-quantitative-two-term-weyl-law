module
public import TwoTermWeylLawLean.R6Interior

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

variable {p q t r : ℝ} {m : ℕ}

/-- In the forbidden region the separation pays for both the order
of the form and the area of the frequency sphere. -/
theorem far_factor (hd : 1 ≤ d) (hp : 0 < p) (hpq : p < q) (hq : q ≤ 1)
    (ht : 1 ≤ t) (hg : 1 ≤ (q-p)*t) (ξ : V d) (hξ : q*t ≤ rho ξ) (m : ℕ) :
    (1+|‖ξ‖-radius (p*t)|)^(d-1+2) * ((q-p)*t)^(d-1) *
      ((q-p)*rho ξ)^(2*m) ≤ 2^(d-1+2) * (|rho ξ-p*t|^2)^(d+m) := by
  let z := |rho ξ-p*t|
  have hn : 0 ≤ z := abs_nonneg _
  have ht' : 0 < t := by linarith
  have hh : (q-p)*t ≤ z := by unfold z; linarith [le_abs_self (rho ξ-p*t)]
  have hz : (q-p)*rho ξ ≤ z := by
    have he : p*t ≤ q*t := mul_le_mul_of_nonneg_right hpq.le ht'.le
    have hq' := hp.trans hpq
    have hc : p*t ≤ (p/q)*rho ξ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hq']
      linarith only [mul_le_mul_of_nonneg_left hξ hp.le]
    have h₁ := mul_le_mul_of_nonneg_left hc hq'.le
    rw [← mul_assoc q (p/q),mul_div_cancel₀ _ hq'.ne'] at h₁
    have h₂ := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr (he.trans hξ))
    unfold z
    linarith only [h₁,h₂,le_abs_self (rho ξ-p*t)]
  have hr := rho_nonneg ξ
  have hw : 1+|‖ξ‖-radius (p*t)| ≤ 2*z := by
    have hh' : |‖ξ‖-radius (p*t)| ≤ z := distance_le ξ _
    linarith
  have hpos : 0 < q-p := sub_pos.mpr hpq
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hw _)
    (pow_le_pow_left₀ (by positivity) hh _) (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) hz _) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow,mul_assoc,mul_assoc,← pow_add,← pow_add,← pow_mul,
    show d-1+2+((d-1)+2*m) = 2*(d+m) by omega]

theorem far_decay (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (m : ℕ)
    (hp : 0 < p) (hpq : p < q) (hq : q ≤ 1)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ ξ : V d, q*t ≤ rho ξ →
      t^(d-1) * (rho ξ^(2*m) * density h φ .closed (p*t) ξ) ≤
        C * kernel d (radius (p*t)) ‖ξ‖ := by
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  obtain ⟨C,hC,hc⟩ := decay hΩ h (d+m) hφ hs
  have hh : 0 < q-p := sub_pos.mpr hpq
  refine ⟨2^(d-1+2)*C/((q-p)^(d-1)*(q-p)^(2*m)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_id.const_mul_atTop hp).eventually (eventually_ge_atTop 1),
    (tendsto_id.const_mul_atTop hh).eventually (eventually_ge_atTop 1)] with t ht ht' hg
  intro ξ hξ
  let I := (finite_below h .closed (p*t)).toFinset
  have hr := rho_nonneg ξ
  have he := hc ξ I |rho ξ-p*t| (abs_nonneg _) fun j hj =>
    crossing hr ht' (Or.inl ⟨(finite_below h .closed _).mem_toFinset.mp hj,
      (mul_le_mul_of_nonneg_right hpq.le (by linarith : 0 ≤ t)).trans hξ⟩)
  have hn : 0 ≤ density h φ .closed (p*t) ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv := (mul_le_mul_of_nonneg_right (far_factor hd hp hpq hq ht hg ξ hξ m) hn).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he (by positivity) :
      _ ≤ (2:ℝ)^(d-1+2)*C)
  unfold kernel
  rw [mul_one_div,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  rw [mul_pow (q-p),mul_pow (q-p)] at hv
  refine le_trans ?_ hv
  exact le_of_eq (by ring)

end Weyl.Packets
