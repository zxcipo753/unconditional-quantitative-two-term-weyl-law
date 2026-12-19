module
public import TwoTermWeylLawLean.JetFocusRank

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Jet
open Variation
open scoped RealInnerProductSpace
variable {d q j k : ℕ} {T : Trial d}

theorem cycle_variation {f g : ℕ → ℝ} (hc : f q = f 0)
    (he : ∀ i < q, |f (i+1)-f i| ≤ g i) {i k : ℕ} (hi : i ≤ q) (hk : k ≤ q) :
    2 * |f i - f k| ≤ ∑ j ∈ Finset.range q, g j := by
  let P := fun m => ∑ j ∈ Finset.range m, g j
  have seg {a b : ℕ} (hab : a ≤ b) (hb : b ≤ q) : |f b - f a| ≤ P b - P a := by
    induction b,hab using Nat.le_induction with
    | base => simp
    | succ b _ ih =>
      have hh : P (b+1) = P b + g b := Finset.sum_range_succ _ _
      linarith [abs_sub_le (f (b+1)) (f b) (f a),ih (by omega),he b hb]
  have h (a b : ℕ) (hab : a ≤ b) (hb : b ≤ q) : 2 * |f b - f a| ≤ P q := by
    have h₁ := seg (a:=0) (b:=a) (Nat.zero_le _) (hab.trans hb)
    have h₂ := seg hb le_rfl
    rw [hc,abs_sub_comm] at h₂
    rw [show P 0 = 0 by simp [P],abs_sub_comm] at h₁
    linarith [abs_sub_le (f b) (f 0) (f a),seg hab hb]
  rcases le_total k i with hle|hle
  · exact h _ _ hle hi
  rw [abs_sub_comm]
  exact h _ _ hle hk

def perimeter (T : Trial d) (q : ℕ) := ∑ i ∈ Finset.range q, T.l (i+1) 0

theorem Germs.speed_sum (h : Germs q j T) (x : Lines d) :
    (∑ i ∈ Finset.range q, T.l (i+1) 0 * ‖fderiv ℝ (T.u (i+1)) 0 x‖)^2 ≤
      perimeter T q * ∑ i ∈ Finset.range q, kinetic T (i+1) x := by
  let r := fun i => Real.sqrt (T.l (i+1) 0)
  let v := fun i => ‖fderiv ℝ (T.u (i+1)) 0 x‖
  have hr (i) (hi : i ∈ Finset.range q) : r i ^ 2 = T.l (i+1) 0 :=
    Real.sq_sqrt (h.pos _ ⟨Nat.succ_pos _,Finset.mem_range.mp hi⟩).le
  have he : ∑ i ∈ Finset.range q, r i * (r i*v i) =
      ∑ i ∈ Finset.range q, T.l (i+1) 0 * v i :=
    Finset.sum_congr rfl fun i hi => by rw [← mul_assoc,← sq,hr i hi]
  have hk : ∑ i ∈ Finset.range q, (r i*v i)^2 =
      ∑ i ∈ Finset.range q, kinetic T (i+1) x :=
    Finset.sum_congr rfl fun i hi => by rw [mul_pow,hr i hi]; rfl
  have ht := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range q) r (fun i => r i*v i)
  rw [he,hk,Finset.sum_congr rfl hr] at ht
  exact ht


end Weyl.Jet
