module

public import TwoTermWeylLawLean.Upgrade58.RobinInputs

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

open Real

theorem count_gap (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : U.IsSymmetric) (hR : Realization Ω D U R)
    (hs : BasisFor Ω D 0 S) {P M : Spectrum d}
    (hm : BasisFor Ω D (fun _ => -(‖U‖+1)) M)
    (hp : BasisFor Ω D (fun _ => ‖U‖) P) (c : Cut) (r : ℝ) :
    |count R.μ c 1 r - count S.μ c 1 r| ≤ count M.μ c 1 r - count P.μ c 1 r := by
  have hM := (constantOp_iff hD _).mpr hm
  have hP := (constantOp_iff hD _).mpr hp
  have hS := (constantOp_iff hD 0).mpr hs
  have hb (x : SpaceY Ω) : |⟪x,U x⟫.re| ≤ ‖U‖ * ‖x‖^2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (U.le_opNorm _) (norm_nonneg _)
  have h₁ := count_antitone hΩ ht hR hP (fun x => by
    rw [constantOp_diag]; exact (abs_le.mp (hb x)).2) c r
  have h₂ := count_antitone hΩ (constantOp_symm _ _) hM hR (fun x => by
    rw [constantOp_diag]; linarith [(abs_le.mp (hb x)).1,sq_nonneg ‖x‖]) c r
  have h₃ := count_antitone hΩ (constantOp_symm _ _) hM hS (fun x => by
    rw [constantOp_diag,constantOp_diag]; exact mul_le_mul_of_nonneg_right
      (by exact neg_nonpos.mpr (by positivity)) (sq_nonneg _)) c r
  have h₄ := count_antitone hΩ (constantOp_symm _ _) hS hP (fun x => by
    rw [constantOp_diag,constantOp_diag]; exact mul_le_mul_of_nonneg_right
      (norm_nonneg _) (sq_nonneg _)) c r
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Nonlocal comparison with purely scalar inputs. The operators need
neither a common eigenbasis nor a compatible ordering of their spectra.
The constant is independent of the cutoff, radius and spatial weight. -/
theorem scalar_transfer (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : U.IsSymmetric) (hR : Realization Ω D U R)
    (hS : Realization Ω D (constantOp Ω 0) S) {P M : Spectrum d}
    (hm : BasisFor Ω D (fun _ => -(‖U‖+1)) M)
    (hp : BasisFor Ω D (fun _ => ‖U‖) P)
    {A B F : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : 0 ≤ F) (C₀ C₁ : ℝ) :
    ∃ C : ℝ, ∀ (c : Cut) {r E : ℝ}, exp 1 ≤ r → 1 / log r ≤ E →
      (let t := (r^2)⁻¹
       Summable (heatTerm M t) ∧ (∑' j, heatTerm M t j) ≤ A * r^d ∧
       (∑' j, heatTerm M t j) - (∑' j, heatTerm P t j) ≤ B * t ^ (1 - (d:ℝ)/2)) →
      count M.μ c 1 r - count P.μ c 1 r ≤ C₀ * r^(d-1) * E →
      count S.μ .closed 1 (r + 1/log r) - count S.μ c 1 r ≤ C₁ * r^(d-1) * E →
      (∀ v : ℝ, 0 < v → v ≤ r → ∀ I : Finset ℕ,
        (∀ i ∈ I, r + v ≤ √(S.μ i) ∧ √(S.μ i) ≤ r + 2*v) →
        bandMass hS I ≤ F * (1+v) * r^(d-1)) →
      let K := joint hS hR c r
      let h₀ : range (lowVectors hS c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inl h)
      let h₁ : range (lowVectors hR c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inr h)
      traceNorm (projector (inside h₁) - projector (inside h₀)) ≤ C * r^(d-1) * E ∧
        ∀ ψ : Func d, MemLp ψ ⊤ (dx Ω) →
          ‖(∫ y, ψ y * (diagonal R c r y : ℂ) ∂dx Ω) -
            (∫ y, ψ y * (diagonal S c r y : ℂ) ∂dx Ω)‖ ≤
              lpNorm ψ ⊤ (dx Ω) * (C * r^(d-1) * E) := by
  have hs : BasisFor Ω D 0 S := (constantOp_iff hD 0).mp hS
  obtain ⟨L,hL,hl⟩ := far_mass (T := constantOp Ω 0) (U := U) (R := R)
    (S := S) (D := D) hΩ
  let C₂ := ‖U‖ * √F * √(exp 1 * B) / 2
  let C₃ := ‖U‖ * L * √(exp 1 * A) * √(exp 1 * B)
  refine ⟨C₀ + 2*C₁ + 224*C₂ + 4*C₃,?_⟩
  intro c r E hr hE hh hg hm' hw
  have hr₁ : 1 ≤ r := (one_le_exp zero_le_one).trans hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hu : 0 < 1 / log r := one_div_pos.mpr
    (log_pos ((one_lt_exp_iff.mpr zero_lt_one).trans_le hr))
  obtain ⟨k,f,hf,h0,hk,hf'⟩ := partition_spectrum hS c hr₀ hu
  obtain ⟨ha,hb⟩ := heat_inputs hΩ hD ht hR c hm hp hr₀ hh
  let I := fun j => (hf j).toFinset
  have mem {i j : ℕ} (hi : i ∈ I j) : f i = j := (hf j).mem_toFinset.mp hi
  have out {j : ℕ} (hj : j ≠ 0) (i) (hi : i ∈ I j) : i ∉ below S c r := by
    rw [← h0]
    exact fun h => hj ((mem hi).symm.trans h)
  have he (j : ℕ) (i) (hi : i ∈ I (j+2)) : S.μ i = (√(S.μ i))^2 :=
    nonlow_square c r (out (by omega) i hi)
  refine realized_transfer hΩ hS hR c hr hE f hf h0 k (C₂ := C₂) (C₃ := C₃)
    (by unfold C₂; positivity) (by unfold C₃; positivity)
    ((count_gap hΩ hD ht hR hs hm hp c r).trans hg) ?_ ?_ ?_
  · exact (mid_count hS c hr₀ hu (I 1) (out (by decide)) fun i hi =>
      (hf' i).1 (mem hi)).trans hm'
  · intro j
    let v := spanWidth (1 / log r) j.val
    have hv : 0 < v := mul_pos (by positivity) hu
    have hj (i) (hi : i ∈ I (j.val+2)) : r + v ≤ √(S.μ i) ∧ √(S.μ i) ≤ r + 2*v := by
      obtain ⟨h₁,h₂⟩ := (hf' i).2.1 j.val j.isLt (mem hi)
      unfold v
      constructor <;> linarith
    exact (near_mass hΩ hS hs hR c _ (fun i => √(S.μ i)) (he j.val) hr₀ hv
      (fun i hi => (hj i hi).1)).trans
      (near_scale hΩ.1 hr₀ hv (norm_nonneg _) hF (by positivity)
        (hw v hv (hk _ j.isLt) _ hj) hb)
  · intro j
    let v := spanWidth r j
    have hv : r ≤ v := le_mul_of_one_le_left hr₀.le (one_le_pow₀ (by norm_num))
    have hj (i) (hi : i ∈ I (j+k+2)) : r + v ≤ √(S.μ i) ∧ √(S.μ i) ≤ r + 2*v := by
      obtain ⟨h₁,h₂⟩ := (hf' i).2.2 j (mem hi)
      unfold v
      constructor <;> linarith
    exact (hl hS hs hR c _ (fun i => √(S.μ i)) (he (j+k)) hr₁ hv
      (fun i hi => (hj i hi).1) (fun i hi => (hj i hi).2)).trans
      (far_scale hr₀ (hr₀.trans_le hv) (by positivity) (by positivity) (by positivity) ha hb)

end Weyl.Upgrade58.NonlocalRobinTraceNorm
