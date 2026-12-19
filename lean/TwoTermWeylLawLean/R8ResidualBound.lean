module
public import TwoTermWeylLawLean.R8MatchEnergy
public import TwoTermWeylLawLean.R8TraceCost

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {J : H →L[ℂ] X} {A : H →L[ℂ] H} {s : ℕ → ℝ} {u : ℕ → H}
    {a E b : ℝ} {I : Finset ℕ}

theorem residual_bound (h : Decomposition J A (fun i => s i + a) u)
    (hc : ∀ x, ‖x‖^2 ≤ 2 * ⟪x,A x⟫.re) (hs : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (hI : ∀ i, s i < E → i ∈ I) (hi : ∀ i ∈ I, s i ≤ E)
    (y : H) (hb : b < E) (ha : a ≤ E) (hy : 0 ≤ E) (hlo : -E ≤ b) :
    let x := residual J s u I E b y
    let Z := ⟪x,A y⟫.re - (b+a)*⟪J x,J y⟫.re
    ‖J x‖^2 ≤ Z ∧ ‖x‖^2 ≤ 8*E*Z := by
  intro x Z
  let g := ∑ i ∈ I, (E-s i)*‖⟪J (u i),J x⟫‖^2
  have hg : 0 ≤ g := Finset.sum_nonneg fun i hi' =>
    mul_nonneg (sub_nonneg.mpr (hi i hi')) (sq_nonneg _)
  have hn (v) : 0 ≤ ⟪v,A v⟫.re := by linarith [hc v,sq_nonneg ‖v‖]
  have he : (E-b)*Z - ⟪x,A x⟫.re + (b+a)*‖J x‖^2 = g :=
    residual_energy h I E y b
  have hm : (E+a)*‖J x‖^2 - ⟪x,A x⟫.re ≤ g := majorant h hn hs hI x
  have hl : ‖J x‖^2 ≤ Z := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
    linarith only [he,hm]
  refine ⟨hl,?_⟩
  have hz : 0 ≤ Z := (sq_nonneg _).trans hl
  have hx' : (b+a)*‖J x‖^2 ≤ 2*E*Z :=
    mul_le_mul (by linarith) hl (sq_nonneg _) (by positivity)
  linarith only [hc x,he,hg,hx',mul_le_mul_of_nonneg_right hlo hz]

end Weyl.Riesz
