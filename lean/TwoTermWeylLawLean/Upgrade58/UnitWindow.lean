module

public import TwoTermWeylLawLean.Upgrade58.BoundaryTail

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

/-- A single boundary restriction estimate at integer frequencies.
The zero band includes the nonpositive spectrum. -/
def UnitWindow (hS : Realization Ω D T S) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ∀ I : Finset ℕ,
    (∀ i ∈ I, ⌊√(S.μ i)⌋₊ = n) → bandMass hS I ≤ A * (1+n)^(d-1)

theorem UnitWindow.band {hS : Realization Ω D T S} (hw : UnitWindow hS) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ r : ℝ, 1 ≤ r → ∀ a v : ℝ, 0 ≤ a → 0 ≤ v → a + v ≤ 3*r →
      ∀ I : Finset ℕ, (∀ i ∈ I, a ≤ √(S.μ i) ∧ √(S.μ i) ≤ a+v) →
        bandMass hS I ≤ F * (1+v) * r^(d-1) := by
  obtain ⟨A,hA,ha⟩ := hw
  refine ⟨2*A*4^(d-1),by positivity,fun r hr a v h₀ hv h₁ I hi => ?_⟩
  let f := fun i => ⌊√(S.μ i)⌋₊
  let J := Finset.Icc ⌊a⌋₊ ⌊a+v⌋₊
  have hm (i) (h : i ∈ I) : f i ∈ J := Finset.mem_Icc.mpr
    ⟨Nat.floor_mono (hi i h).1,Nat.floor_mono (hi i h).2⟩
  have hc : (J.card : ℝ) ≤ 2*(1+v) := by
    unfold J
    rw [Nat.card_Icc,Nat.cast_sub (Nat.le_succ_of_le (Nat.floor_mono (by linarith : a ≤ a+v))),
      Nat.cast_succ]
    linarith [Nat.floor_le (by linarith : 0 ≤ a+v),Nat.lt_floor_add_one a]
  unfold bandMass
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  have h (n) (hn : n ∈ J) : bandMass hS (I.filter fun i => f i = n) ≤ A * (4*r)^(d-1) := by
    have hn' : (n:ℝ) ≤ a+v := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans
      (Nat.floor_le (by linarith))
    exact (ha n _ (fun i h => (Finset.mem_filter.mp h).2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hA)
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hr' : 0 < r := by linarith
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ A * (4*r)^(d-1))).trans_eq
    (by rw [mul_pow]; ring)

theorem UnitWindow.cumulative {hS : Realization Ω D (constantOp Ω 0) S}
    (hw : UnitWindow hS) (hΩ : Domain Ω) (hR : Realization Ω D U R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, bandMass hR (lowSet hR .closed r) ≤ C * r^d := by
  obtain ⟨F,hF,h⟩ := hw.band
  refine ⟨12*F,by positivity,?_⟩
  filter_upwards [boundary_dilation hΩ hS hR,eventually_ge_atTop 1] with r hr hr'
  have ht := h r hr' 0 (2*r) le_rfl (by linarith) (by linarith) (lowSet hS .closed (2*r))
    (fun i hi => ⟨sqrt_nonneg _, by rw [zero_add]; exact sqrt_le_iff.mpr ⟨by linarith,in_low hS .closed _ hi⟩⟩)
  refine hr.trans ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  have hp : 0 < r := by linarith
  rw [show r^d = r^(d-1)*r by rw [← pow_succ,Nat.sub_add_cancel (by have := hΩ.1; omega : 1 ≤ d)]]
  linarith [mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ F*r^(d-1))]

end Weyl.Upgrade58.NonlocalRobinTraceNorm
