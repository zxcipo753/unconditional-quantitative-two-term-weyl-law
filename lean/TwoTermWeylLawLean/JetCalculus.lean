module

public import TwoTermWeylLawLean.Jets
public import TwoTermWeylLawLean.TestDerivative

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

theorem polynomial_smooth (P : MvPolynomial (Fin k) ℝ) :
    ContDiff ℝ ∞ (fun x : V k => MvPolynomial.eval (fun i => x i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add _ _ h g => simp only [map_add]; exact h.add g
  | mul_X _ i h =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact h.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem poly.smooth {f : V k → ℝ} (h : poly j f) : ContDiff ℝ ∞ f := by
  obtain ⟨P,_,he⟩ := h
  rw [funext he]
  exact polynomial_smooth P

theorem polyV.smooth {f : V k → V d} (h : polyV j f) : ContDiff ℝ ∞ f :=
  contDiff_euclidean.mpr fun i => (h i).smooth

theorem axis_expansion (x : V k) : (∑ i, x i • axis i) = x := by
  ext j
  change EuclideanSpace.proj j (∑ i, x i • axis i) = _
  rw [map_sum]
  simp [axis,PiLp.single_apply]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : V k → F}

theorem same.fst (h : same j f g) (hj : 1 ≤ j) :
    fderiv ℝ f 0 = fderiv ℝ g 0 := by
  ext1 x
  have he := congrArg (fun D : V k [×1]→L[ℝ] F => D (fun _ => x)) (h.2 1 hj)
  simpa only [iteratedFDeriv_one_apply] using he

theorem same.test (h : same j f g) (hj : 1 ≤ j) {x : V k} {u v : F}
    (hf : TestD f 0 x u) (hg : TestD g 0 x v) : u = v := by
  obtain ⟨D,hd,rfl⟩ := hf
  obtain ⟨E,he,rfl⟩ := hg
  rw [← hd.fderiv,← he.fderiv,h.fst hj]

theorem same.one (he : f 0 = g 0) (hd : fderiv ℝ f 0 = fderiv ℝ g 0) :
    same 1 f g := by
  refine ⟨he,?_⟩
  intro n hn
  interval_cases n
  · ext m
    rw [iteratedFDeriv_zero_apply,iteratedFDeriv_zero_apply,he]
  · ext m
    rw [iteratedFDeriv_one_apply,iteratedFDeriv_one_apply,hd]

theorem same.zero (he : f 0 = g 0) : same 0 f g := by
  refine ⟨he,?_⟩
  intro n hn
  have : n = 0 := by omega
  subst n
  ext m
  rw [iteratedFDeriv_zero_apply,iteratedFDeriv_zero_apply,he]

theorem first_test (hf : ContDiff ℝ ∞ f) (x : V k) :
    TestD f 0 x (fderiv ℝ f 0 x) := TestD.of_diff (hf.differentiable (by simp) 0) x

theorem unit_tangent {U : V k → V d} (hu : ContDiff ℝ ∞ U)
    (hs : same j (fun s => ⟪U s,U s⟫) (fun _ => 1)) (hj : 1 ≤ j) (x : V k) :
    ⟪fderiv ℝ U 0 x,U 0⟫ = 0 := by
  have ht := first_test hu x
  have he := hs.test hj (ht.dot ht) (TestD.const _ _ 1)
  rw [real_inner_comm (fderiv ℝ U 0 x)] at he
  linarith

end Jet
end Weyl
