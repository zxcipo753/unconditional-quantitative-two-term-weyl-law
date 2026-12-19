module
public import TwoTermWeylLawLean.StrainDimension
public import TwoTermWeylLawLean.StrainCoercive
public import TwoTermWeylLawLean.SystemScaling

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

variable {P : VectorField d → Prop} {Q : VectorField d → ℝ}

def Growth (Ω : Set (V d)) (P : VectorField d → Prop) (Q : VectorField d → ℝ) : Prop :=
  (∀ c E, BddAbove (dimensions P (velocityMass Ω) Q c E)) ∧
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℝ in atTop, ∀ c,
    ((sSup (dimensions P (velocityMass Ω) Q c (r^2)) : ℕ) : ℝ) ≤ B*r^d

theorem growth (hΩ : Domain Ω) {a b : ℝ} (ha : 0 < a)
    (h : ∀ u, P u → allFields Ω u ∧ a*strain Ω u ≤ Q u + b*velocityMass Ω u) :
    Growth Ω P Q := by
  obtain ⟨B,hB,hb⟩ := polynomial hΩ
  let F := Real.sqrt ((1+|b|)/a)
  have hF : 0 < F := by unfold F; positivity
  have hc : ∀ᶠ r : ℝ in atTop, ∀ c E, E ≤ r^2 →
      ∀ n ∈ dimensions P (velocityMass Ω) Q c E, (n:ℝ) ≤ B*F^d*r^d := by
    filter_upwards [(tendsto_id.const_mul_atTop hF).eventually hb,eventually_ge_atTop 1]
      with r hr hp
    rintro c E he n ⟨u,hu⟩
    rw [mul_assoc,← mul_pow]
    apply hr n
    refine ⟨u,fun z hz => ?_⟩
    obtain ⟨ht,hm,hq⟩ := hu z hz
    obtain ⟨hf,hs⟩ := h _ ht
    refine ⟨hf,hm,?_⟩
    have hh : Q (∑ i, z i • u i) ≤ E * velocityMass Ω (∑ i, z i • u i) := by
      cases c; exact hq; exact le_of_lt hq
    have hl : E + b ≤ (1+|b|)*r^2 := by
      linarith [le_abs_self b,mul_le_mul_of_nonneg_left (one_le_pow₀ hp (n:=2)) (abs_nonneg b)]
    change strain Ω _ ≤ (F*r)^2 * _
    rw [mul_pow,show F^2 = (1+|b|)/a from Real.sq_sqrt (by positivity),
      div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀' ha]
    linarith only [hs,hh,mul_le_mul_of_nonneg_right hl hm.le]
  constructor
  · intro c E
    obtain ⟨r,hr,h₁,h₂⟩ := (hc.and ((eventually_ge_atTop 1).and (eventually_ge_atTop E))).exists
    obtain ⟨n,hn⟩ := exists_nat_gt (B*F^d*r^d)
    exact ⟨n,fun m hm => Nat.cast_le (α := ℝ) |>.mp
      ((hr c E (h₂.trans (le_self_pow₀ h₁ (by decide))) m hm).trans hn.le)⟩
  refine ⟨B*F^d,by positivity,?_⟩
  filter_upwards [hc,eventually_gt_atTop 0] with r hr hp
  intro c
  apply (Nat.le_floor_iff (by positivity : 0 ≤ B*F^d*r^d)).mp
  exact csSup_le' fun n hn => Nat.le_floor (hr c _ le_rfl n hn)

theorem elastic (hΩ : Domain Ω) (w : Wall) {l : ℝ} (hl : 0 < d*l+2) :
    Growth Ω (mixed Ω w) (fun u => 2*strain Ω u + l*mass Ω (div u)) :=
  growth (a := min 2 (d*l+2)) (b := 0) hΩ (lt_min (by norm_num) hl)
    fun _ hu => ⟨hu.1,by simpa using coercive (l:=l) hu.1⟩

theorem slip_nonnegative (hΩ : Domain Ω) {r : ℝ} (hr : 0 ≤ r) :
    Growth Ω (fun u => mixed Ω .neumann u ∧ ∀ᵐ x ∂dx Ω, div u x = 0)
      (Slip.constantEnergy Ω 1 r) := by
  apply growth (a := 2) (b := 0) hΩ (by norm_num)
  intro u hu
  refine ⟨hu.1.1,?_⟩
  simp only [Slip.constantEnergy,mul_one,zero_mul,add_zero]
  exact le_add_of_nonneg_right (mul_nonneg hr (integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Weyl.Strain
