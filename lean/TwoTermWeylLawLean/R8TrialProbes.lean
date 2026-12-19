module
public import TwoTermWeylLawLean.R6Plate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

def synth {E : Type} [AddCommGroup E] [Module ℂ E] (u : Fin n → E) :
    (Fin n → ℂ) →ₗ[ℂ] E where
  toFun z := ∑ i, z i • u i
  map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro c x; simp [Finset.smul_sum,smul_smul]

variable {u : Fin n → Func d}

def probe (Ω : Set (V d)) (S : Spectrum d) (r : ℝ) (k : Func d)
    (u : Fin n → Func d) (j : Option (Fin d)) :=
  synth (fun a (i : below S .closed r) => pair Ω (k * Plate.jet j (u a)) (S.φ i).f)

theorem probe_apply (hΩ : Domain Ω) (hS : BasisFor Ω (frontier Ω) 0 S)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hk : ContDiff ℝ ∞ k) (r : ℝ) (j : Option (Fin d))
    (z : Fin n → ℂ) (i : below S .closed r) :
    probe Ω S r k u j z i = pair Ω (k * Plate.jet j (synth u z)) (S.φ i).f := by
  have he : k * Plate.jet j (synth u z) = ∑ a, z a • (k * Plate.jet j (u a)) := by
    change k * Plate.jet j (∑ a, z a • u a) = _
    rw [Plate.jet_sum _ hu,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_smul_comm _ _ _
  rw [he,Clamped.pair_sum (hS.1 i).1.1.1 (fun a => k * Plate.jet j (u a)) (fun a =>
    bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (hk.mul (Plate.jet_smooth (hu a) j)).continuous)]
  simp only [probe,synth,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem synth_smooth (hu : ∀ i, ContDiff ℝ ∞ (u i)) (z : Fin n → ℂ) :
    ContDiff ℝ ∞ (synth u z) := by
  rw [show synth u z = fun x => ∑ i, z i * u i x by ext; simp [synth,Finset.sum_apply]]
  exact ContDiff.sum fun i _ => contDiff_const.mul (hu i)

end Weyl.Packets
