module
public import TwoTermWeylLawLean.R6Elastic

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows
variable {U : Set (V 2)} {f : Func 2}

def rotate (f : Func 2) : Fin 2 → Func 2 :=
  ![partialAt 1 f, -partialAt 0 f]

theorem rotation (hf : clamped U 2 f) : ∀ i, clamped U 1 (rotate f i) := by
  intro i
  fin_cases i
  · exact Clamped.lower hf 1
  have hh := Clamped.lower hf 0
  change clamped U 1 (-partialAt 0 f)
  refine ⟨hh.1.neg,fun y hy j hj I => ?_⟩
  have : j = 0 := by omega
  subst j
  simp [coordJet,iteratedFDeriv_zero_apply,Clamped.wall hh le_rfl y hy]

theorem solenoidal (hf : ContDiff ℝ ∞ f) : div (fieldOf (rotate f)) = 0 := by
  funext x
  simp only [div,fieldOf,VectorField.entry,Fin.sum_univ_two,rotate,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [mixed_partial hf 0 1]
  simp [partialAt,fderiv_neg]

theorem stream_mass (hU : Domain U) (hf : ContDiff ℝ ∞ f) :
    velocityMass U (fieldOf (rotate f)) = energy U 1 f := by
  rw [Clamped.energy_one hU hf]
  simp [velocityMass,Fin.sum_univ_two,fieldOf,VectorField.entry,rotate,mass,add_comm]

theorem stream_energy (hU : Domain U) (hf : clamped U 2 f) (r : ℝ) :
    Slip.constantEnergy U 1 r (fieldOf (rotate f)) = energy U 2 f := by
  have he := (strain_exact hU (rotation hf)).1
  have hz : mass U (div (fieldOf (rotate f))) = 0 := by simp [solenoidal hf.1,mass]
  have hn : energy U 1 (-partialAt 0 f) = energy U 1 (partialAt 0 f) := by
    simpa using energy_scale (m:=1) U (smooth_partial hf.1 0) (-1)
  have hw : ∫ y, Slip.wallMass (fieldOf (rotate f)) y ∂area U = 0 := by
    simp [Slip.wallMass,fieldOf,VectorField.entry]
  rw [Slip.constantEnergy,hw,mul_zero,add_zero,mul_one,he,hz,add_zero,Plate.hessian hU hf.1]
  simp [Fin.sum_univ_two,rotate,hn,add_comm]

end Weyl.Packets
