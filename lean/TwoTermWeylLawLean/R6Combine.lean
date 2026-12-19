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


variable {n m : ℕ}

theorem grad_sum {f : Fin n → Func 2} (hf : ∀ i, clamped U 2 (f i)) (z : Fin n → ℂ) :
    ∑ i, z i • fieldOf ((fun k => partialAt k (f i))) = fieldOf ((fun k => partialAt k (∑ i, z i • f i))) := by
  funext k
  rw [Finset.sum_apply]
  have he := partial_sum (fun i => (hf i).1) z k
  apply Prod.ext
  · simp only [Prod.fst_sum,Pi.smul_apply,Prod.smul_fst,fieldOf,he]
  apply Prod.ext
  · funext j
    simp only [Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,fieldOf,Finset.sum_apply,
      Pi.smul_apply,he]
    exact (partial_sum (fun i => (Clamped.lower (hf i) k).1) z j).symm
  simp [Prod.snd_sum,fieldOf]


theorem combine {v : Fin n → Func 2} {u : Fin m → Func 2}
    (hv : ∀ i, clamped U 2 (v i)) (hu : ∀ i, clamped U 2 (u i)) :
    ∃ F : Fin (n+m) → VectorField 2, ∀ z : Fin (n+m) → ℂ,
      ∑ i, z i • F i = fieldOf (helm (∑ i, z (Fin.castAdd m i) • v i)
        (∑ i, z (Fin.natAdd n i) • u i)) := by
  refine ⟨Fin.append (fun i => fieldOf (fun k => partialAt k (v i)))
    (fun i => fieldOf (rotate (u i))),fun z => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  let a := fun i => z (Fin.castAdd m i)
  let b := fun i => z (Fin.natAdd n i)
  rw [grad_sum hv a,stream_sum hu b]
  have hf : ContDiff ℝ ∞ (∑ i, a i • v i) := by
    rw [show ∑ i, a i • v i = fun x => ∑ i, a i * v i x by ext; simp [Finset.sum_apply]]
    exact ContDiff.sum fun i _ => contDiff_const.mul (hv i).1
  have hg : ContDiff ℝ ∞ (∑ i, b i • u i) := by
    rw [show ∑ i, b i • u i = fun x => ∑ i, b i * u i x by ext; simp [Finset.sum_apply]]
    exact ContDiff.sum fun i _ => contDiff_const.mul (hu i).1
  funext k
  have hr : ContDiff ℝ ∞ (rotate (∑ i, b i • u i) k) := by
    fin_cases k
    · exact smooth_partial hg 1
    exact (smooth_partial hg 0).neg
  simp only [fieldOf,Pi.add_apply,Prod.mk_add_mk,zero_add,helm]
  exact congrArg (fun w => (_, w, (0 : Func 2))) (funext fun j =>
    (add_partial (smooth_partial hf k) hr j).symm)

end Weyl.Packets
