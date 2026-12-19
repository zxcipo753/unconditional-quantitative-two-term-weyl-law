module

public import TwoTermWeylLawLean.JetAgreement
public import TwoTermWeylLawLean.TaylorPolynomial
public import TwoTermWeylLawLean.JetCoordinates

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f g h l : V k → F}

theorem Match.add (u : Match j f g) (v : Match j h l) :
    Match j (fun x => f x + h x) (fun x => g x + l x) :=
  (u.pair v).map (A := fun p => p.1 + p.2) (contDiffAt_fst.add contDiffAt_snd)

theorem Match.sub (u : Match j f g) (v : Match j h l) :
    Match j (fun x => f x - h x) (fun x => g x - l x) :=
  (u.pair v).map (A := fun p => p.1 - p.2) (contDiffAt_fst.sub contDiffAt_snd)

theorem Match.smul {a b : V k → ℝ} (u : Match j a b) (v : Match j f g) :
    Match j (fun x => a x • f x) (fun x => b x • g x) :=
  (u.pair v).map (A := fun p => p.1 • p.2) (contDiffAt_fst.smul contDiffAt_snd)

theorem Match.dot {a b u v : V k → V d} (h : Match j a b) (g : Match j u v) :
    Match j (fun x => ⟪a x,u x⟫) (fun x => ⟪b x,v x⟫) :=
  (h.pair g).map (A := fun p => ⟪p.1,p.2⟫) (contDiffAt_fst.inner ℝ contDiffAt_snd)

theorem Match.apply_map {a b : V k → F →L[ℝ] G} (u : Match j a b) (v : Match j f g) :
    Match j (fun x => a x (f x)) (fun x => b x (g x)) :=
  (u.pair v).map (A := fun p => p.1 p.2) (contDiffAt_fst.clm_apply contDiffAt_snd)

theorem Match.drop {a b : V k → V d} (u : Match j a b) :
    Match j (fun x => dropLast (a x)) (fun x => dropLast (b x)) :=
  u.map (A := front d) (front d).contDiff.contDiffAt

theorem Match.final_coord {a b : V k → V d} (u : Match j a b) :
    Match j (fun x => last (a x)) (fun x => last (b x)) := by
  have he : last (d := d) = rear d := funext fun w => (rear_apply w).symm
  rw [he]
  exact u.map (A := rear d) (rear d).contDiff.contDiffAt

theorem Match.axis_deriv (u : Match j f g) (hj : 1 ≤ j) (i : Fin k) :
    Match (j-1) (fun x => fderiv ℝ f x (axis i)) (fun x => fderiv ℝ g x (axis i)) :=
  (u.derivative hj).apply_map (Match.refl contDiffAt_const)

theorem trunc_match (f : V k → ℝ) (hf : ContDiffAt ℝ ∞ f 0) (j : ℕ) :
    Match j (truncate j f) f :=
  ⟨(trunc_poly f j).smooth.contDiffAt,hf,trunc_same (hf.of_le (by simp))⟩

theorem trunc_matchV (f : V k → V d) (hf : ContDiffAt ℝ ∞ f 0) (j : ℕ) :
    Match j (truncate j f) f :=
  ⟨(trunc_polyV f j).smooth.contDiffAt,hf,trunc_same (hf.of_le (by simp))⟩

end Jet
end Weyl
