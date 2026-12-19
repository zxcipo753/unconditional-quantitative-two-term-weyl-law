module
public import TwoTermWeylLawLean.R5Transverse
public import TwoTermWeylLawLean.R5Circuit

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Jet
open Variation
open scoped RealInnerProductSpace
variable {d q j k : ℕ} {T : Trial d}

/-- Sharp cancellation of the longitudinal displacement, followed by a
two-sided estimate along the complementary arcs of the closed polygon. -/
theorem Germs.width_bound (h : Germs q j T) (hj : 2 ≤ j) (hk : k ∈ Icc 1 q)
    {x : Lines d} (hx : fderiv ℝ (T.P k) 0 x = 0) (i : ℕ) (hi : i ∈ Icc 1 q) :
    4 * width T x i ^ 2 ≤ perimeter T q * ∑ a ∈ Finset.range q, kinetic T (a+1) x := by
  let f := fun a => width T x (if a=q then 1 else a+1)
  let g := fun a => T.l (a+1) 0 * ‖fderiv ℝ (T.u (a+1)) 0 x‖
  have hq := hk.1.trans hk.2
  have hf (a : ℕ) (ha : a < q) : f a = width T x (a+1) := by simp [f,ha.ne]
  have he (a : ℕ) (ha : a < q) : |f (a+1)-f a| ≤ g a := by
    rw [hf a ha]
    exact h.edge_width hj ⟨Nat.succ_pos a,ha⟩ x
  have hc : f q = f 0 := by rw [hf 0 hq]; simp [f]
  have hk' : k-1 < q := by have := hk.1; have := hk.2; omega
  have hi' : i-1 < q := by have := hi.1; have := hi.2; omega
  have hv := cycle_variation hc he hi'.le hk'.le
  rw [hf _ hi',hf _ hk',Nat.sub_add_cancel hi.1,Nat.sub_add_cancel hk.1,
    show width T x k = 0 by simp [width,hx,tang],sub_zero] at hv
  have hh := (pow_le_pow_left₀ (by positivity) hv 2).trans (h.speed_sum x)
  rwa [mul_pow,sq_abs,show (2:ℝ)^2 = 4 by norm_num] at hh

/-- Even after deleting one vertex and imposing fewer than d-1 linear
constraints, a total positive curvature budget of 4 / perimeter is necessary. -/
theorem Germs.curvature (h : Germs q j T) (hj : 2 ≤ j) (hk : k ∈ Icc 1 q)
    {m : ℕ} (hm : m < d-1) (L : Lines d →ₗ[ℝ] V m)
    (c : ℕ → ℝ) (hn : ∀ i ∈ Icc 1 q, 0 ≤ c i)
    (hb : ∀ x, L x = 0 → ∀ i ∈ Icc 1 q, i ≠ k → bending T i x ≤ c i * width T x i ^ 2) :
    4 ≤ perimeter T q * ∑ a ∈ Finset.range q, c (a+1) := by
  let F := L.comp (fixedContact T k).subtype
  have hh : ¬ Function.Injective F := by
    intro hi
    have hr := LinearMap.finrank_le_finrank_of_injective hi
    rw [h.fixed_dimension hj hk,finrank_euclideanSpace_fin] at hr
    omega
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hh
  push Not at hh
  obtain ⟨x,hl,hx⟩ := hh
  have hx' : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  have hp : fderiv ℝ (T.P k) 0 x.val = 0 := x.property
  let E := ∑ a ∈ Finset.range q, kinetic T (a+1) x.val
  have he : 0 < E := by
    unfold E
    rw [← h.balance (hk.1.trans hk.2) hj]
    exact h.focusing hj hk hx' hp
  apply le_of_mul_le_mul_right _ he
  change 4 * (∑ a ∈ Finset.range q, kinetic T (a+1) x.val) ≤ _ * E
  conv_lhs => rw [← h.balance (hk.1.trans hk.2) hj]
  conv_rhs => lhs; rw [Finset.mul_sum]
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a ha
  have hi : a+1 ∈ Icc 1 q := ⟨Nat.succ_pos _,Finset.mem_range.mp ha⟩
  have h₁ : bending T (a+1) x.val ≤ c (a+1) * width T x.val (a+1)^2 := by
    by_cases ha' : a+1=k
    · simp [ha',bending,width,hp,tang]
    exact hb x.val hl _ hi ha'
  have h₂ := mul_le_mul_of_nonneg_left (h.width_bound hj hk hp _ hi) (hn _ hi)
  unfold E
  linarith only [h₁,h₂]


end Weyl.Jet
