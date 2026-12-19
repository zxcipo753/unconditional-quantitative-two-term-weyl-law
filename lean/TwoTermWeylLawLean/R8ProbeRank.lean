module
public import TwoTermWeylLawLean.R8TrialProbes
public import TwoTermWeylLawLean.R8PlateMiss

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

variable {r t α : ℝ} {w : Func d}

theorem probe_rank (hΩ : Domain Ω) (hS : BasisFor Ω (frontier Ω) 0 S)
    {u : Fin n → Func d} (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hw : ContDiff ℝ ∞ w) (hk : ContDiff ℝ ∞ k) (r t : ℝ) :
    ∃ X : Submodule ℂ (Fin n → ℂ),
      (n:ℝ) ≤ count S.μ .closed 1 t + d*count S.μ .closed 1 r + finrank ℂ X ∧
      ∀ z ∈ X, misses Ω S t (w*synth u z) ∧
        ∀ i, misses Ω S r (k * partialAt i (synth u z)) := by
  classical
  let J := ↥(below S .closed t)
  let K := ↥(below S .closed r)
  let T : (Fin n → ℂ) →ₗ[ℂ] ((J → ℂ) × (Fin d → K → ℂ)) :=
    (probe Ω S t w u none).prod (LinearMap.pi fun i => probe Ω S r k u (some i))
  refine ⟨T.ker,?_,fun z hz => ⟨fun i hi => ?_,fun i j hj => ?_⟩⟩
  · let := (finite_below hS .closed t).fintype
    let := (finite_below hS .closed r).fintype
    have hh := T.finrank_range_add_finrank_ker
    have hb := T.range.finrank_le
    rw [finrank_pi,Fintype.card_fin] at hh
    rw [finrank_prod,finrank_pi,finrank_pi_fintype] at hb
    have he : n ≤ (below S .closed t).ncard + d * (below S .closed r).ncard +
        finrank ℂ T.ker := by
      refine hh.symm.le.trans (Nat.add_le_add_right ?_ _)
      simpa [J,K,Module.finrank_pi,Set.fintypeCard_eq_ncard] using hb
    simpa [count,below] using (Nat.cast_le (α:=ℝ)).mpr he
  · have he : T z = 0 := hz
    have hh : probe Ω S t w u none z ⟨i,hi⟩ = 0 :=
      congrFun (congrArg Prod.fst he) ⟨i,hi⟩
    rw [probe_apply hΩ hS hu hw] at hh
    exact hh
  have he : T z = 0 := hz
  have hh : probe Ω S r k u (some i) z ⟨j,hj⟩ = 0 :=
    congrFun (congrFun (congrArg Prod.snd he) i) ⟨j,hj⟩
  rw [probe_apply hΩ hS hu hk] at hh
  exact hh

end Weyl.Packets
