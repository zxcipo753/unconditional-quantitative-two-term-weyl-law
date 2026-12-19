module
public import TwoTermWeylLawLean.R6Vector

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows
variable {n : ℕ}

def row (v : Fin n → Func d) (i : Fin n) : Func d × (Fin d → Func d) × Func d :=
  (v i, fun j => partialAt j (v i), 0)

def copies (v : Fin n → Func d) (k : Fin (d*n)) : VectorField d :=
  let ij := finProdFinEquiv.symm k
  Pi.single ij.1 (row v ij.2)

def weights (z : Fin (d*n) → ℂ) (i : Fin d) (j : Fin n) := z (finProdFinEquiv (i,j))

def rows (v : Fin n → Func d) (z : Fin (d*n) → ℂ) (i : Fin d) :=
  ∑ j, weights z i j • v j

theorem copies_sum {v : Fin n → Func d} (hv : ∀ i, ContDiff ℝ ∞ (v i)) (z : Fin (d*n) → ℂ) :
    ∑ k, z k • copies v k = fieldOf (rows v z) := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=d) (n:=n))
    (fun k => z k • copies v k),Fintype.sum_prod_type]
  funext i
  simp only [Finset.sum_apply,copies,Equiv.symm_apply_apply,Pi.smul_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
    apply Prod.ext
    · simp [Prod.fst_sum,row,fieldOf,rows,weights]
    apply Prod.ext
    · funext j
      simp [Prod.snd_sum,Prod.fst_sum,row,fieldOf,rows,partial_sum hv,Finset.sum_apply,weights]
    simp [Prod.snd_sum,row,fieldOf]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji.symm]
  simp

theorem weights_ne {z : Fin (d*n) → ℂ} (hz : z ≠ 0) :
    ∃ i : Fin d, weights z i ≠ (0 : Fin n → ℂ) := by
  by_contra! hh
  apply hz
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m:=d) (n:=n)).surjective k
  exact congrFun (hh i) j

end Weyl.Packets
