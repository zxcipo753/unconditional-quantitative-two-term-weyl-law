module
public import TwoTermWeylLawLean.R5Bridge

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Jet
open Variation
open scoped RealInnerProductSpace
variable {d q j k : ℕ} {T : Trial d}

theorem Germs.arc_bound (h : Germs q j T) (hj : 2 ≤ j) (hk : k ∈ Icc 1 q)
    {x : Lines d} (hx : fderiv ℝ (T.P k) 0 x = 0) (i : ℕ) (hi : i ∈ Icc 1 q) :
    perimeter T q * width T x i ^ 2 ≤
      arc T i k * (perimeter T q - arc T i k) * ∑ a ∈ Finset.range q, kinetic T (a+1) x := by
  let f := fun a => width T x (if a=q then 1 else a+1)
  have hq := hk.1.trans hk.2
  have hf (a : ℕ) (ha : a < q) : f a = width T x (a+1) := by simp [f,ha.ne]
  have he (a : ℕ) (ha : a < q) :
      |f (a+1)-f a| ≤ T.l (a+1) 0 * ‖fderiv ℝ (T.u (a+1)) 0 x‖ := by
    rw [hf a ha]
    exact h.edge_width hj ⟨Nat.succ_pos a,ha⟩ x
  have hc : f q = f 0 := by rw [hf 0 hq]; simp [f]
  have hk' : k-1 < q := by have := hk.1; have := hk.2; omega
  have hi' : i-1 < q := by have := hi.1; have := hi.2; omega
  have hv := bridge_energy h x he hc (show min (i-1) (k-1) ≤ max (i-1) (k-1) from min_le_max)
    (max_le hi'.le hk'.le)
  have hm : (f (max (i-1) (k-1))-f (min (i-1) (k-1)))^2 = width T x i^2 := by
    have hz : f (k-1) = 0 := by
      rw [hf _ hk',Nat.sub_add_cancel hk.1]
      simp [width,hx,tang]
    have hu : f (i-1) = width T x i := by rw [hf _ hi',Nat.sub_add_cancel hi.1]
    rcases le_total (i-1) (k-1) with hs|hs
    · rw [max_eq_right hs,min_eq_left hs,hz,hu,zero_sub,neg_sq]
    rw [max_eq_left hs,min_eq_right hs,hz,hu,sub_zero]
  dsimp only at hv
  rw [hm] at hv
  exact hv

def curvatureSum (T : Trial d) (q k : ℕ) (c : ℕ → ℝ) :=
  ∑ i ∈ Finset.range q, c (i+1) * arc T (i+1) k * (perimeter T q - arc T (i+1) k)

theorem Germs.arc_curvature (h : Germs q j T) (hj : 2 ≤ j) (hk : k ∈ Icc 1 q)
    {m : ℕ} (hm : m < d-1) (L : Lines d →ₗ[ℝ] V m)
    (c : ℕ → ℝ) (hn : ∀ i ∈ Icc 1 q, 0 ≤ c i)
    (hb : ∀ x, L x = 0 → ∀ i ∈ Icc 1 q, i ≠ k → bending T i x ≤ c i * width T x i ^ 2) :
    perimeter T q ≤ curvatureSum T q k c := by
  let F := L.comp (fixedContact T k).subtype
  have hh : ¬ Function.Injective F := by
    intro hi
    have hr := LinearMap.finrank_le_finrank_of_injective hi
    rw [h.fixed_dimension hj hk,finrank_euclideanSpace_fin] at hr
    omega
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hh
  push Not at hh
  obtain ⟨x,hl,hx⟩ := hh
  have hp : fderiv ℝ (T.P k) 0 x.val = 0 := x.property
  let E := ∑ a ∈ Finset.range q, kinetic T (a+1) x.val
  have he : 0 < E := by
    unfold E
    rw [← h.balance (hk.1.trans hk.2) hj]
    exact h.focusing hj hk (fun he => hx (Subtype.ext he)) hp
  have hL : 0 ≤ perimeter T q := Finset.sum_nonneg fun _ ha =>
    (h.pos _ ⟨Nat.succ_pos _,Finset.mem_range.mp ha⟩).le
  apply le_of_mul_le_mul_right _ he
  conv_lhs => unfold E; rw [← h.balance (hk.1.trans hk.2) hj]
  unfold curvatureSum
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a ha
  have hi : a+1 ∈ Icc 1 q := ⟨Nat.succ_pos _,Finset.mem_range.mp ha⟩
  have h₁ : bending T (a+1) x.val ≤ c (a+1) * width T x.val (a+1)^2 := by
    by_cases ha' : a+1=k
    · simp [ha',bending,width,hp,tang]
    exact hb x.val hl _ hi ha'
  have h₂ := mul_le_mul_of_nonneg_left (h.arc_bound hj hk hp _ hi) (hn _ hi)
  unfold E
  linarith only [mul_le_mul_of_nonneg_left h₁ hL,h₂]


theorem failure_of_arc_deficit
    (h : ∀ T : Trial d, Germs q (j+2) T →
      ∃ k ∈ Icc 1 q, ∃ m < d-1, ∃ L : Lines d →ₗ[ℝ] V m, ∃ c : ℕ → ℝ,
        (∀ i ∈ Icc 1 q, 0 ≤ c i) ∧ curvatureSum T q k c < perimeter T q ∧
        ∀ x, L x = 0 → ∀ i ∈ Icc 1 q, i ≠ k → bending T i x ≤ c i * width T x i ^ 2) :
    (failures d q).Nonempty := by
  by_contra hn
  obtain ⟨T,ht⟩ := Infinite.trials hn
  obtain ⟨k,hk,m,hm,L,c,hc,he,hb⟩ := h _ (ht j).1
  exact he.not_ge ((ht j).1.arc_curvature (by omega) hk hm L c hc hb)

end Weyl.Jet
