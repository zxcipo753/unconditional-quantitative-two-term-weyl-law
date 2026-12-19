module
public import TwoTermWeylLawLean.Upgrade58.InteriorCount
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


def zones (r t K x : ℝ) (n : ℕ) : Prop :=
  (n = 1 → x ≤ t) ∧ (n = 2 → t ≤ x ∧ x ≤ K) ∧
    (n = 3 → K ≤ x ∧ x ≤ r) ∧ (∀ j, n = j+4 → spanWidth r j ≤ x ∧ x ≤ 2*spanWidth r j)

theorem three_zones (hs : Realization Ω D T S) (c : Cut) {r : ℝ} (hr : 0 < r) (t K : ℝ) :
    ∃ f : ℕ → ℕ, (∀ j, (f ⁻¹' {j}).Finite) ∧ f ⁻¹' {0} = below S c r ∧
      ∀ i, zones r t K (√(S.μ i) - r) (f i) := by
  classical
  have cover (x : ℝ) : ∃ n, n ≠ 0 ∧ zones r t K x n := by
    by_cases ha : x ≤ t
    · exact ⟨1,by decide,fun _ => ha,by omega,by omega,fun _ h => by omega⟩
    by_cases hb : x ≤ K
    · exact ⟨2,by decide,by omega,fun _ => ⟨le_of_not_ge ha,hb⟩,by omega,fun _ h => by omega⟩
    by_cases hc : x ≤ r
    · exact ⟨3,by decide,by omega,by omega,fun _ => ⟨le_of_not_ge hb,hc⟩,fun _ h => by omega⟩
    obtain ⟨j,hj⟩ := span_cover hr (le_of_not_ge hc)
    refine ⟨j+4,by omega,by omega,by omega,by omega,fun i hi => ?_⟩
    rwa [show i = j by omega]
  choose g hg using cover
  let f := fun i => if i ∈ below S c r then 0 else g (√(S.μ i) - r)
  have he : f ⁻¹' {0} = below S c r := by
    ext i
    change f i = 0 ↔ _
    by_cases h : i ∈ below S c r
    · simp [f,h]
    · simp [f,h,(hg _).1]
  have h (i) : zones r t K (√(S.μ i) - r) (f i) := by
    unfold f
    split
    · exact ⟨by omega,by omega,by omega,fun j h => by omega⟩
    · exact (hg _).2
  refine ⟨f,?_,he,h⟩
  have sub (n : ℕ) (b : ℝ) (hb : ∀ i, f i = n → √(S.μ i) - r ≤ b) :
      (f ⁻¹' {n}).Finite := by
    refine (hs.finite .closed (r+b)).subset ?_
    intro i hi
    change S.μ i ≤ (r+b)^2
    exact (sqrt_le_iff.mp (show √(S.μ i) ≤ r+b by linarith [hb i hi])).2
  rintro (_|_|_|_|j)
  · rw [he]; exact hs.finite c r
  · exact sub 1 t fun i hi => (h i).1 hi
  · exact sub 2 K fun i hi => ((h i).2.1 hi).2
  · exact sub 3 r fun i hi => ((h i).2.2.1 hi).2
  · exact sub _ (2*spanWidth r j) fun i hi => ((h i).2.2.2 j hi).2

theorem zone_estimate (hΩ : Domain Ω)
    (hS : Realization Ω D T S) (hs : BasisFor Ω D 0 S) (hR : Realization Ω D U R)
    (c : Cut) (I : Finset ℕ) {r v A B ε : ℝ} (hr : 0 < r) (hv : 0 < v)
    (hl : ∀ i ∈ I, r + v ≤ √(S.μ i)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : bandMass hS I ≤ A * r^d) (hb : bandMass hR (lowSet hR c r) ≤ B * r^d)
    (he : ‖U‖ * √A * √B ≤ ε * (2*v)) :
    traceNorm (Compression.block (bandVectors hS I) (bandVectors hR (lowSet hR c r))) ≤
      ε * r^(d-1) := by
  have hx (i) (hi : i ∈ I) : S.μ i = (√(S.μ i))^2 :=
    (sq_sqrt (sqrt_pos.mp (lt_of_lt_of_le (by positivity) (hl i hi))).le).symm
  refine (near_mass hΩ hS hs hR c I _ hx hr hv hl).trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (sqrt_le_sqrt ha) (sqrt_le_sqrt hb) (sqrt_nonneg _) (sqrt_nonneg _))
      (norm_nonneg U)).trans ?_
  rw [sqrt_mul hA,sqrt_mul hB,mul_mul_mul_comm (√A),← sq,sq_sqrt (by positivity : 0 ≤ r^d),
    ← mul_assoc,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ r^d)).trans_eq ?_
  rw [show r^d = r^(d-1)*r by rw [← pow_succ,Nat.sub_add_cancel (by have := hΩ.1; omega : 1 ≤ d)]]
  ring

end Weyl.Upgrade58.NonlocalRobinTraceNorm

