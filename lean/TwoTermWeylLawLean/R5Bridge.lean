module
public import TwoTermWeylLawLean.R5Jacobi

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Jet
open Variation
open scoped RealInnerProductSpace
variable {d q j k : ℕ} {T : Trial d}

/-- Length along the nonwrapping arc. The complementary length enters
symmetrically, so neither of the two arcs is preferred. -/
def arc (T : Trial d) (i k : ℕ) :=
  ∑ a ∈ Finset.Ico (min (i-1) (k-1)) (max (i-1) (k-1)), T.l (a+1) 0

theorem subarc_energy (h : Germs q j T) (x : Lines d) {f : ℕ → ℝ}
    (he : ∀ i < q, |f (i+1) - f i| ≤ T.l (i+1) 0 * ‖fderiv ℝ (T.u (i+1)) 0 x‖)
    (I : Finset ℕ) (hi : I ⊆ Finset.range q) :
    (∑ i ∈ I, (f (i+1) - f i))^2 ≤
      (∑ i ∈ I, T.l (i+1) 0) * ∑ i ∈ I, kinetic T (i+1) x := by
  let r := fun i => Real.sqrt (T.l (i+1) 0)
  let v := fun i => ‖fderiv ℝ (T.u (i+1)) 0 x‖
  have hr (i) (hi' : i ∈ I) : r i ^ 2 = T.l (i+1) 0 :=
    Real.sq_sqrt (h.pos _ ⟨Nat.succ_pos _,Finset.mem_range.mp (hi hi')⟩).le
  have ha : |∑ i ∈ I, (f (i+1)-f i)| ≤ ∑ i ∈ I, r i * (r i*v i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi' => ?_)
    rw [← mul_assoc,← sq,hr i hi']
    exact he _ (Finset.mem_range.mp (hi hi'))
  have hk : ∑ i ∈ I, (r i*v i)^2 = ∑ i ∈ I, kinetic T (i+1) x :=
    Finset.sum_congr rfl fun i hi' => by rw [mul_pow,hr i hi']; rfl
  have ht := Finset.sum_mul_sq_le_sq_mul_sq I r (fun i => r i*v i)
  rw [hk,Finset.sum_congr rfl hr] at ht
  exact (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) ha 2).trans ht)

theorem bridge_energy (h : Germs q j T) (x : Lines d) {f : ℕ → ℝ}
    (he : ∀ i < q, |f (i+1) - f i| ≤ T.l (i+1) 0 * ‖fderiv ℝ (T.u (i+1)) 0 x‖)
    (hc : f q = f 0) {a b : ℕ} (ha : a ≤ b) (hb : b ≤ q) :
    let p := ∑ i ∈ Finset.Ico a b, T.l (i+1) 0
    perimeter T q * (f b - f a)^2 ≤
      p*(perimeter T q-p) * ∑ i ∈ Finset.range q, kinetic T (i+1) x := by
  intro p
  let I := Finset.Ico a b
  let J := Finset.range q \ I
  have hi : I ⊆ Finset.range q := fun i hi =>
    Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le hb)
  have hj : J ⊆ Finset.range q := Finset.sdiff_subset
  have add (g : ℕ → ℝ) : ∑ i ∈ J, g i + (∑ i ∈ I, g i) = ∑ i ∈ Finset.range q, g i :=
    Finset.sum_sdiff hi
  have hp : 0 ≤ p := Finset.sum_nonneg fun _ hm =>
    (h.pos _ ⟨Nat.succ_pos _,Finset.mem_range.mp (hi hm)⟩).le
  have ht : (∑ i ∈ J, T.l (i+1) 0) + p = perimeter T q := add _
  have hp' : 0 ≤ perimeter T q - p := by
    rw [← ht,add_sub_cancel_right]
    exact Finset.sum_nonneg fun _ hm =>
      (h.pos _ ⟨Nat.succ_pos _,Finset.mem_range.mp (hj hm)⟩).le
  have h₁ := subarc_energy h x he I hi
  have h₂ := subarc_energy h x he J hj
  have hr : ∑ i ∈ I, (f (i+1)-f i) = f b-f a := Finset.sum_Ico_sub f ha
  have hs := add (fun i => f (i+1)-f i)
  rw [hr,Finset.sum_range_sub,hc,sub_self] at hs
  rw [hr] at h₁
  rw [eq_neg_of_add_eq_zero_left hs,neg_sq,eq_sub_of_add_eq ht] at h₂
  rw [← add (fun i => kinetic T (i+1) x)]
  change (f b - f a)^2 ≤ p * _ at h₁
  linarith only [mul_le_mul_of_nonneg_left h₁ hp',mul_le_mul_of_nonneg_left h₂ hp]


end Weyl.Jet
