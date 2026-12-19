module
public import TwoTermWeylLawLean.Upgrade58.HeatGrowth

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

def matched (J : H →L[ℂ] X) (s : ℕ → ℝ) (u : ℕ → H)
    (I : Finset ℕ) (E b : ℝ) (y : H) :=
  ∑ i ∈ I, ((min (E-b) (E-s i) : ℝ) : ℂ) • ⟪J (u i),J y⟫ • u i

def residual (J : H →L[ℂ] X) (s : ℕ → ℝ) (u : ℕ → H)
    (I : Finset ℕ) (E b : ℝ) (y : H) :=
  ((E-b:ℝ):ℂ) • y - matched J s u I E b y

omit [CompleteSpace X] in
theorem residual_coeff (h : Decomposition J A (fun i => s i + a) u)
    (I : Finset ℕ) (E b : ℝ) (y : H) (i : ℕ) (hi : i ∈ I) :
    ⟪J (u i),J (residual J s u I E b y)⟫ =
      ((max 0 (s i-b) : ℝ) : ℂ) * ⟪J (u i),J y⟫ := by
  let c := fun i => ((min (E-b) (E-s i) : ℝ) : ℂ) * ⟪J (u i),J y⟫
  have hp : J (matched J s u I E b y) = ∑ j ∈ I, c j • J (u j) := by
    simp [matched,c,smul_smul]
  rw [residual,map_sub,map_smul,inner_sub_right,inner_smul_right,hp,
    h.orth.inner_right_sum c hi]
  unfold c
  rw [← sub_mul,← Complex.ofReal_sub]
  congr 2
  rcases le_total (s i) b with hl|hl
  · rw [min_eq_left (by linarith),max_eq_left (by linarith),sub_self]
  rw [min_eq_right (by linarith),max_eq_right (by linarith)]
  ring

theorem min_identity (b E t : ℝ) (z : ℂ) :
    ((min (E-b) (E-t) : ℝ):ℂ) * (z * (((t+a : ℝ):ℂ)*conj (((max 0 (t-b):ℝ):ℂ)*z))) -
      ((b+a:ℝ):ℂ)*(((min (E-b) (E-t) : ℝ):ℂ) * (z * conj (((max 0 (t-b):ℝ):ℂ)*z))) =
      ((E-t:ℝ):ℂ) * ((‖((max 0 (t-b):ℝ):ℂ)*z‖^2:ℝ):ℂ) := by
  rcases le_total t b with hl|hl
  · simp [max_eq_left (sub_nonpos.mpr hl)]
  rw [max_eq_right (sub_nonneg.mpr hl),min_eq_right (by linarith)]
  rw [Complex.ofReal_pow,← Complex.conj_mul']
  simp only [Complex.ofReal_add,Complex.ofReal_sub]
  ring

end Weyl.Riesz
