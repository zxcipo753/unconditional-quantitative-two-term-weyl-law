module

public import TwoTermWeylLawLean.JetCalculus

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : V k → F}

/-- Smooth germ representatives with equal derivatives up to degree j.
The smoothness conditions are kept with the equalities so that the
Taylor chain rule can be applied repeatedly. -/
structure Match (j : ℕ) (f g : V k → F) : Prop where
  left : ContDiffAt ℝ ∞ f 0
  right : ContDiffAt ℝ ∞ g 0
  eqs : same j f g

theorem Match.refl (h : ContDiffAt ℝ ∞ f 0) : Match j f f :=
  ⟨h,h,rfl,fun _ _ => rfl⟩

theorem Match.symm (h : Match j f g) : Match j g f :=
  ⟨h.right,h.left,h.eqs.1.symm,fun i hi => (h.eqs.2 i hi).symm⟩

theorem Match.trans {l : V k → F} (h : Match j f g) (h' : Match j g l) :
    Match j f l :=
  ⟨h.left,h'.right,h.eqs.1.trans h'.eqs.1,fun i hi =>
    (h.eqs.2 i hi).trans (h'.eqs.2 i hi)⟩

theorem Match.lower {i : ℕ} (h : Match j f g) (hi : i ≤ j) : Match i f g :=
  ⟨h.left,h.right,h.eqs.1,fun _ hl => h.eqs.2 _ (hl.trans hi)⟩

theorem Match.germ (h : ContDiffAt ℝ ∞ f 0) (he : f =ᶠ[𝓝 0] g) : Match j f g :=
  ⟨h,h.congr_of_eventuallyEq he.symm,he.eq_of_nhds,
    fun i _ => (he.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds⟩

theorem compose_terms {P Q : FormalMultilinearSeries ℝ E F}
    {R S : FormalMultilinearSeries ℝ F G} {n : ℕ}
    (h : ∀ i ≤ n, P i = Q i) (k : ∀ i ≤ n, R i = S i) :
    R.taylorComp P n = S.taylorComp Q n := by
  apply Finset.sum_congr rfl
  intro c _
  have hc : (fun i => P (c.partSize i)) = (fun i => Q (c.partSize i)) :=
    funext fun i => h _ (c.partSize_le i)
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition,
    FormalMultilinearSeries.compAlongOrderedFinpartition,hc,k _ c.length_le]

theorem Match.map (h : Match j f g) {A : F → G} (ha : ContDiffAt ℝ ∞ A (f 0)) :
    Match j (fun x => A (f x)) (fun x => A (g x)) := by
  have hb : ContDiffAt ℝ ∞ A (g 0) := h.eqs.1 ▸ ha
  refine ⟨ha.comp 0 h.left,hb.comp 0 h.right,congrArg A h.eqs.1,?_⟩
  intro n hn
  change iteratedFDeriv ℝ n (A ∘ f) 0 = iteratedFDeriv ℝ n (A ∘ g) 0
  rw [iteratedFDeriv_comp ha h.left (by simp),iteratedFDeriv_comp hb h.right (by simp),
    h.eqs.1]
  exact compose_terms (fun _ hi => h.eqs.2 _ (hi.trans hn)) (fun _ _ => rfl)

theorem Match.pair {a b : V k → G} (h : Match j f g) (k : Match j a b) :
    Match j (fun x => (f x,a x)) (fun x => (g x,b x)) := by
  refine ⟨h.left.prodMk k.left,h.right.prodMk k.right,Prod.ext h.eqs.1 k.eqs.1,?_⟩
  intro n hn
  rw [iteratedFDeriv_prodMk h.left k.left (by simp),iteratedFDeriv_prodMk h.right k.right
    (by simp),h.eqs.2 n hn,k.eqs.2 n hn]

theorem Match.derivative (h : Match j f g) (hj : 1 ≤ j) :
    Match (j-1) (fderiv ℝ f) (fderiv ℝ g) := by
  refine ⟨h.left.fderiv_right (by simp),h.right.fderiv_right (by simp),h.eqs.fst hj,?_⟩
  intro n hn
  ext v x
  have hh := congrArg (fun T : V k [×(n+1)]→L[ℝ] F => T (Fin.snoc v x))
    (h.eqs.2 (n+1) (by omega))
  simpa only [iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last] using hh

end Jet
end Weyl
