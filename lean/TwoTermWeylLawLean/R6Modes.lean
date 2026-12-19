module
public import TwoTermWeylLawLean.R6Decouple

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

open Windows
variable {U : Set (V 2)} {f g : Func 2}


theorem helm_clamp (hf : clamped U 2 f) (hg : clamped U 2 g) (i) : clamped U 1 (helm f g i) := by
  have ha := Clamped.lower hf i
  have hb := rotation hg i
  refine ⟨ha.1.add hb.1,fun y hy j hj I => ?_⟩
  have : j = 0 := by omega
  subst j
  simp [coordJet,iteratedFDeriv_zero_apply,helm,Clamped.wall ha le_rfl y hy,Clamped.wall hb le_rfl y hy]

theorem helm_div (hf : clamped U 2 f) (hg : clamped U 2 g) :
    div (fieldOf (helm f g)) = lap f := by
  funext x
  have he := congrFun (solenoidal hg.1) x
  change ∑ i, partialAt i (rotate g i) x = 0 at he
  have hh (i) : partialAt i (helm f g i) = partialAt i (partialAt i f) + partialAt i (rotate g i) :=
    add_partial (smooth_partial hf.1 i) (rotation hg i).1 i
  change (∑ i, partialAt i (helm f g i) x) = ∑ i, coordJet f x 2 (fun _ => i)
  simp only [hh,Pi.add_apply,Finset.sum_add_distrib,he,add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha := congrFun (Clamped.deriv_succ hf.1 (m:=1) (fun _ => i)) x
  simp only [Clamped.deriv,coordJet,iteratedFDeriv_one_apply,Fin.init] at ha
  exact ha.symm

theorem helm_energy (hU : Domain U) (hf : clamped U 2 f) (hg : clamped U 2 g) (l : ℝ) :
    2 * strain U (fieldOf (helm f g)) + l * mass U (div (fieldOf (helm f g))) =
      (l+2) * energy U 2 f + energy U 2 g := by
  have he : ∑ i, energy U 1 (helm f g i) = energy U 2 f + energy U 2 g := by
    have ha (i) := Clamped.energy_one hU (helm_clamp hf hg i).1
    simp only [ha,helm_partial hf.1 hg.1]
    rw [Finset.sum_comm,Plate.hessian hU hf.1,Plate.hessian hU hg.1,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => decouple hU (Clamped.lower hf i) (Clamped.lower hg i)
  rw [(strain_exact hU (helm_clamp hf hg)).1,helm_div hf hg,laplace_mass hU hf,he]
  ring

end Weyl.Packets
