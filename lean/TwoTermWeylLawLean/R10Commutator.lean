module
public import TwoTermWeylLawLean.R10Gradient

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


def grad (h : BasisFor Ω D 0 S) (j : ℕ) (i : Fin d) := data h j (some i)

theorem weak_test (hΩ : Domain Ω) (h : BasisFor Ω D 0 S) (j : ℕ)
    (hp : ContDiff ℝ ∞ φ) (hz : ∀ y ∈ frontier Ω, φ y = 0) :
    ∑ i, act (grad h j i) (partialAt i φ) = (S.μ j : ℂ) * act (vec h j) φ := by
  let K := Complex.conjCLE.toContinuousLinearMap
  have he : Essential Ω D (smoothField (K ∘ φ)) :=
    ⟨(smooth_essential hΩ.2.2.1 hΩ.2.2.2.1 (Impact.wall_null hΩ)
      (K.contDiff.comp hp) (fun y hy => by simp [hz y hy])).1,Eventually.of_forall fun _ => rfl⟩
  have hh := (h.1 j).2.2 _ he
  have ha (i : Fin d) (x : V d) : partialAt i (K ∘ φ) x = conj (partialAt i φ x) := by
    rw [partialAt,(K.comp_hasFDerivAt (hp.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  have hb (x) : (K ∘ φ) x = conj (φ x) := rfl
  simp only [Pi.zero_apply,Complex.ofReal_zero,zero_mul,integral_zero,add_zero,
    smoothField,pair,ha,hb,starRingEnd_apply,star_star] at hh
  refine Eq.trans ?_ (hh.trans (congrArg (_ * ·) (integral_congr_ae
    ((vec_ae h j).symm.mul EventuallyEq.rfl))))
  exact Finset.sum_congr rfl fun i _ => integral_congr_ae
    (((h.1 j).1.1.2.2 i).1.coeFn_toLp.mul EventuallyEq.rfl)

theorem green (hΩ : Domain Ω) (h : BasisFor Ω D 0 S) (j : ℕ) (i : Fin d)
    (hp : ContDiff ℝ ∞ φ) (hz : ∀ y ∈ frontier Ω, φ y = 0) :
    act (grad h j i) φ + act (vec h j) (partialAt i φ) = 0 := by
  have hu := (h.1 j).1.1
  have he := (hu.2.2 i).2 φ hp
  have hzero : (∫ y, (S.φ j).tr y * φ y * ((normal Ω y i : ℝ) : ℂ) ∂area Ω) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [wall_ae Ω] with y hy
    simp [hz y hy]
  have hi : Integrable (fun x => (S.φ j).g i x * φ x) (dx Ω) :=
    (hu.2.2 i).1.integrable_mul (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hp.continuous)
  have hj : Integrable (fun x => (S.φ j).f x * fderiv ℝ φ x (axis i)) (dx Ω) :=
    hu.1.integrable_mul (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_partial hp i).continuous)
  rw [hzero,integral_add hi hj] at he
  exact (congrArg₂ (· + ·) (integral_congr_ae ((hu.2.2 i).1.coeFn_toLp.mul EventuallyEq.rfl))
    (integral_congr_ae ((vec_ae h j).mul EventuallyEq.rfl))).trans he

theorem commutator (hΩ : Domain Ω) (h : BasisFor Ω D 0 S) (j : ℕ)
    (hp : ContDiff ℝ ∞ φ) (hz : ∀ y ∈ frontier Ω, φ y = 0) (ξ : V d) :
    ((S.μ j - rho ξ^2 : ℝ) : ℂ) * locF (vec h j) φ ξ =
      (∑ i, locF (grad h j i) (partialAt i φ) ξ) -
      ∑ i, symbol ξ i * locF (vec h j) (partialAt i φ) ξ := by
  have hs : ContDiff ℝ ∞ (φ * phase ξ) := hp.mul (phase_smooth ξ)
  have hz' : ∀ y ∈ frontier Ω, (φ*phase ξ) y = 0 := fun y hy => by simp [hz y hy]
  have he := weak_test hΩ h j hs hz'
  have hi (i : Fin d) (v : Space Ω) :
      act v (partialAt i (φ*phase ξ)) =
        locF v (partialAt i φ) ξ + symbol ξ i * locF v φ ξ := by
    rw [partial_phase ξ i hp,act_add hΩ.2.2.1 hΩ.2.2.2.1 v
      (φ:=partialAt i φ * phase ξ) (ψ:=symbol ξ i • (φ * phase ξ))
      ((smooth_partial hp i).mul (phase_smooth ξ)) (contDiff_const.smul hs),act_smul]
    rfl
  have ht : (∑ i, symbol ξ i ^ 2) = -((rho ξ:ℂ)^2) := by
    rw [symbol_sum,rho]
    push_cast
    ring
  rw [Complex.ofReal_sub,Complex.ofReal_pow,sub_mul,locF,← he,← neg_neg ((rho ξ:ℂ)^2),
    ← ht,neg_mul,sub_neg_eq_add,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hc := green hΩ h j i hs hz'
  rw [hi] at hc
  rw [hi]
  unfold locF at hc ⊢
  rw [eq_neg_of_add_eq_zero_left hc]
  ring


end Weyl.Fringe
