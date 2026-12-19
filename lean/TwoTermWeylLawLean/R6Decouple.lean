module
public import TwoTermWeylLawLean.R6Slip
public import TwoTermWeylLawLean.R6BucklingLaw

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

open Windows
variable {U : Set (V 2)} {f g : Func 2}


def helm (f g : Func 2) : Fin 2 → Func 2 := fun i => partialAt i f + rotate g i

theorem add_partial (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i) :
    partialAt i (f+g) = partialAt i f + partialAt i g := by
  funext x
  simp only [partialAt,fderiv_add (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x),Pi.add_apply]
  rfl

theorem plus_mass (hU : Domain U) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    mass U (f+g) = mass U f + mass U g + 2 * (pair U f g).re := by
  have hh := (symm_formula (bounded_memLp hU.2.2.1 hU.2.2.2.1 hf.continuous)
    (bounded_memLp hU.2.2.1 hU.2.2.2.1 hg.continuous)).1
  rw [← hh]
  simp only [mass,Pi.add_apply,norm_div,Complex.norm_ofNat,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp; ring)

theorem decouple (hU : Domain U) (hf : clamped U 1 f) (hg : clamped U 1 g) :
    (∑ i, mass U (helm f g i)) = energy U 1 f + energy U 1 g := by
  have hh : ∀ i, clamped U 1 (![f,g] i) := by intro i; fin_cases i; exact hf; exact hg
  have he := cross_identity hU hh 0 1
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at he
  have hn (a b : Func 2) : pair U a (-b) = -pair U a b := by simp [pair,integral_neg]
  have hm (b : Func 2) : mass U (-b) = mass U b := by simp [mass]
  rw [Clamped.energy_one hU hf.1,Clamped.energy_one hU hg.1]
  simp only [Fin.sum_univ_two,helm,rotate,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [plus_mass hU (smooth_partial hf.1 0) (smooth_partial hg.1 1),
    plus_mass hU (smooth_partial hf.1 1) (show ContDiff ℝ ∞ (-partialAt 0 g) from
      (smooth_partial hg.1 0).neg),hm,hn,he,Complex.neg_re]
  ring

theorem helm_partial (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i j) :
    partialAt j (helm f g i) = helm (partialAt j f) (partialAt j g) i := by
  fin_cases i
  · change partialAt j (partialAt 0 f + partialAt 1 g) =
      partialAt 0 (partialAt j f) + partialAt 1 (partialAt j g)
    rw [add_partial (smooth_partial hf _) (smooth_partial hg _),mixed_partial hf,mixed_partial hg]
  change partialAt j (partialAt 1 f + -partialAt 0 g) =
    partialAt 1 (partialAt j f) + -partialAt 0 (partialAt j g)
  rw [add_partial (smooth_partial hf _) (show ContDiff ℝ ∞ (-partialAt 0 g) from
      (smooth_partial hg 0).neg),mixed_partial hf,← mixed_partial hg j 0]
  congr 1
  funext x
  simp [partialAt,fderiv_neg]

end Weyl.Packets
