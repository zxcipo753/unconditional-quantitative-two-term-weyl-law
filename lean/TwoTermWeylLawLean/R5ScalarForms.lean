module
public import TwoTermWeylLawLean.WindowSystems
public import TwoTermWeylLawLean.Green

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

open scoped ComplexConjugate
open Dirichlet

def scalarPart (u : Form d 0) := component u (axis ∘ (Fin.elim0 : Fin 0 → Fin d))

theorem scalar_pair (u v : Form d 0) : formPair Ω u v = pair Ω (scalarPart u) (scalarPart v) := by
  unfold formPair scalarPart
  rw [Fintype.sum_unique,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [Subsingleton.elim (default : Fin 0 → Fin d) Fin.elim0]

theorem scalar_mode (hΩ : Domain Ω) {s : ℝ} {u : Form d 0}
    (hu : hodgeMode Ω .dirichlet false s u) :
    ScalarMode Ω (frontier Ω) 0 s (smoothField (scalarPart u)) := by
  let v := axis ∘ (Fin.elim0 : Fin 0 → Fin d)
  refine smooth_dirichlet_mode hΩ.2.2.1 hΩ.2.2.2.1 (Impact.wall_null hΩ)
    (hu.1 v) (fun y hy => (hu.2.2 y hy).2 v fun i => Fin.elim0 i) ?_
  filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
  refine Eq.trans (congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)) ((hu.2.1 x hx).1 v)
  have hh := congrFun (Clamped.deriv_succ (hu.1 v) (m:=1) (fun _ => i)) x
  simp only [Clamped.deriv,coordJet,iteratedFDeriv_one_apply,Fin.init] at hh
  exact hh.symm

theorem pair_self_real (f : Func d) : pair Ω f f = (mass Ω f : ℂ) := by
  simp only [pair,mass,Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal]

variable {n : ℕ} {u : Fin n → Func d}

theorem partial_sum (hu : ∀ i, ContDiff ℝ ∞ (u i)) (z : Fin n → ℂ) (j : Fin d) :
    partialAt j (∑ i, z i • u i) = ∑ i, z i • partialAt j (u i) := by
  funext x
  have he : (∑ i, z i • u i) = fun y => ∑ i, z i * u i y := by
    funext y; simp [Finset.sum_apply]
  rw [he,partialAt,fderiv_fun_sum (fun i _ =>
    ((hu i).differentiable (by simp) x).const_mul (z i))]
  simp only [sum_apply,Finset.sum_apply,partialAt,Pi.smul_apply,
    fderiv_const_mul ((hu _).differentiable (by simp) x),smul_apply,smul_eq_mul]

theorem scalar_coordinates (hΩ : Domain Ω) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (ho : ∀ i j, pair Ω (u i) (u j) = if i=j then 1 else 0) (z : Fin n → ℂ) (j : Fin n) :
    pair Ω (u j) (∑ i, z i • u i) = conj (z j) := by
  have hi (i) := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (hu i).continuous
  rw [← pair_swap,Clamped.pair_sum (hi j) u hi]
  simp [ho]


end Weyl.Windows
