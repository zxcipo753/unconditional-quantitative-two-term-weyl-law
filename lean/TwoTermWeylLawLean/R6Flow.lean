module
public import TwoTermWeylLawLean.R6Stream

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows
variable {U : Set (V 2)} {n : ℕ} {f : Fin n → Func 2}

theorem rotate_sum (hf : ∀ i, ContDiff ℝ ∞ (f i)) (z : Fin n → ℂ) (k : Fin 2) :
    rotate (∑ i, z i • f i) k = ∑ i, z i • rotate (f i) k := by
  fin_cases k <;> simp [rotate,partial_sum hf,Finset.sum_neg_distrib]

theorem stream_sum (hf : ∀ i, clamped U 2 (f i)) (z : Fin n → ℂ) :
    ∑ i, z i • fieldOf (rotate (f i)) = fieldOf (rotate (∑ i, z i • f i)) := by
  funext k
  rw [Finset.sum_apply]
  have he := rotate_sum (fun i => (hf i).1) z k
  apply Prod.ext
  · simp only [Prod.fst_sum,Pi.smul_apply,Prod.smul_fst,fieldOf,he]
  apply Prod.ext
  · funext j
    simp only [Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,fieldOf,Finset.sum_apply,
      Pi.smul_apply,he]
    exact (partial_sum (fun i => (rotation (hf i) k).1) z j).symm
  simp [Prod.snd_sum,fieldOf]

theorem stream_rank (hU : Domain U) (r t : ℝ)
    (hn : n ∈ dimensions (clamped U 2) (energy U 1) (energy U 2) .closed (t^2)) :
    (n:ℝ) ≤ slipCount U r t := by
  obtain ⟨f,hf⟩ := hn
  have hv (i) : clamped U 2 (f i) := by
    have he := hf (Pi.single i 1) (by intro h; simpa using congrFun h i)
    have ha : ∑ j, (Pi.single i (1:ℂ) : Fin n → ℂ) j • f j = f i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      simp
    rw [ha] at he
    exact he.1
  apply Nat.cast_le.mpr
  apply le_csSup ((Strain.slip hU one_pos r).1 .closed _)
  refine ⟨fun i => fieldOf (rotate (f i)),fun z hz => ?_⟩
  obtain ⟨hu,hm,he⟩ := hf z hz
  dsimp only
  rw [stream_sum hv,stream_mass hU hu.1,stream_energy hU hu]
  refine ⟨⟨field_mixed hU (rotation hu) .neumann,?_⟩,hm,he⟩
  simp [solenoidal hu.1]

end Weyl.Packets
