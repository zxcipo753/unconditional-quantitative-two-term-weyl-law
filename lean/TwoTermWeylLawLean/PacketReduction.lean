module

public import TwoTermWeylLawLean.PacketError
public import TwoTermWeylLawLean.NeumannBasis

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Budget

variable {d : ℕ} {Ω : Set (V d)} {R : ℝ → ℝ} {β : ℝ}

/-- The analytic inequality just before the observation budget is
inserted in Section 13. No estimate for small L is required. -/
def PacketEstimate (Ω : Set (V d)) (β : ℝ) (R : ℝ → ℝ) : Prop :=
  ∃ (u A a : ℝ) (m : ℕ), 0 < u ∧ 0 < A ∧ 0 < a ∧ ∀ᶠ t in atTop,
    ∀ L : ℕ, m ≤ L → (L:ℝ) ≤ a * Real.log t →
      normalized d R t ≤ A * packetCost Ω (2+diam Ω) u β t L

theorem restricted_of_packets (hΩ : Domain Ω) (hp : PacketEstimate Ω β R) :
    Restricted Ω β R := by
  obtain ⟨u,A,a,m,hu,hA,ha,he⟩ := hp
  obtain ⟨K,hK,hc⟩ := packet_cost_le hΩ (D := 2+diam Ω)
    (add_nonneg (by norm_num) diam_nonneg) hu ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc
  let j := max 1 (max m N)
  let P := 1 + (liouville Ω).real univ
  have hj : 1 ≤ j := le_max_left _ _
  have hP : 1 ≤ P := le_add_of_nonneg_right measureReal_nonneg
  have h₁ : A*K ≤ A*K*P := le_mul_of_one_le_right (by positivity) hP
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  refine ⟨A*K*P,a,j,lt_of_lt_of_le (by positivity) h₁,ha,?_⟩
  filter_upwards [he,eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((j:ℝ)/a))] with t ht h ht'
  have hl (L : ℕ) (hm : j ≤ L) (hL : (L:ℝ) ≤ a * Real.log t) :
      normalized d R t ≤ A*K * dynamicCost Ω β t L := by
    have hm' : m ≤ L := (le_max_left m N).trans ((le_max_right 1 _).trans hm)
    have hn : N ≤ L := (le_max_right m N).trans ((le_max_right 1 _).trans hm)
    rw [mul_assoc]
    exact (ht L hm' hL).trans (mul_le_mul_of_nonneg_left (hN L hn t h hL β) hA.le)
  constructor
  · refine (hl j le_rfl ((div_le_iff₀' ha).mp ht')).trans (mul_le_mul_of_nonneg_left ?_
      (by positivity))
    have hW : (∫ z, W Ω j (t ^ (-β)) z ∂liouville Ω) ≤
        (∫ _ : State d, (1:ℝ) ∂liouville Ω) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => W_nonneg)
        (integrable_const _) (Eventually.of_forall fun _ => W_le_one)
    rw [integral_const,smul_eq_mul,mul_one] at hW
    exact add_le_add (div_le_self zero_le_one (by exact_mod_cast hj)) hW
  · exact fun L hm hL => (hl L hm hL).trans
      (mul_le_mul_of_nonneg_right h₁ (dynamic_nonneg _ _ _ _))

end Budget

/-- Conditional on spectral realization and the stated analytic packet
estimate for both boundary conditions and both cutoff conventions. -/
theorem theoremC_of_packets
    (hp : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      ∀ (w : Wall) (β : ℝ), 0 < β → β < 1/2 →
        Spectral Ω (w.D Ω) 0 fun S => ∀ c, Budget.PacketEstimate Ω β (err Ω w S c)) :
    TheoremC := by
  apply dynamic_iff_restricted.mpr
  intro d Ω hΩ w β hβ hb
  obtain ⟨hs,h⟩ := hp d Ω hΩ w β hβ hb
  exact ⟨hs,fun S hS c => Budget.restricted_of_packets hΩ (h S hS c)⟩

/-- The Dirichlet graph construction supplies the Dirichlet realization. -/
theorem theoremC_of_neumann_and_packets
    (hn : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∃ S, BasisFor Ω ∅ 0 S)
    (hp : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      ∀ (w : Wall) (β : ℝ), 0 < β → β < 1/2 → ∀ S, BasisFor Ω (w.D Ω) 0 S →
        ∀ c, Budget.PacketEstimate Ω β (err Ω w S c)) : TheoremC := by
  apply theoremC_of_packets
  intro d Ω hΩ w β hβ hb
  refine ⟨?_, hp d Ω hΩ w β hβ hb⟩
  cases w
  · exact Dirichlet.basis hΩ
  · exact hn d Ω hΩ

/-- Both pure-wall realizations exist independently of the packet estimate. -/
theorem theoremC_of_packet_estimate
    (hp : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      ∀ (w : Wall) (β : ℝ), 0 < β → β < 1/2 → ∀ S, BasisFor Ω (w.D Ω) 0 S →
        ∀ c, Budget.PacketEstimate Ω β (err Ω w S c)) : TheoremC :=
  theoremC_of_neumann_and_packets (fun _ _ hΩ => Boundary.neumann_basis hΩ) hp

end Weyl
