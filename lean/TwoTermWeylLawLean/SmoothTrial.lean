module

public import TwoTermWeylLawLean.JetOperations

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {q n : ℕ} {T : Trial d}

/-- The test equations on smooth representatives. Their Taylor
polynomials will be constructed, not assumed. -/
structure Valid (q j : ℕ) (T : Trial d) : Prop where
  a : ContDiffAt ℝ ∞ T.a 0
  b : ContDiffAt ℝ ∞ T.b 0
  u : ∀ i ≤ q, ContDiffAt ℝ ∞ (T.u i) 0
  P : ∀ i ∈ Icc 1 q, ContDiffAt ℝ ∞ (T.P i) 0
  l : ∀ i ∈ Icc 1 q, ContDiffAt ℝ ∞ (T.l i) 0
  unit : ∀ i ≤ q, same j (fun s => ⟪T.u i s,T.u i s⟫) (fun _ => 1)
  close : same j (T.u q) (T.u 0)
  angle : same j (fun s => dropLast (T.u 0 s)) (fun s => last (T.u 0 s) • T.a s)
  base : same j (fun s => dropLast (T.P 1 s)) (fun s => T.b s + last (T.P 1 s) • T.a s)
  nz : last (T.u 0 0) ≠ 0
  invertible : Function.Bijective (fderiv ℝ (fun s => (T.a s,T.b s)) 0)
  edge : ∀ i ∈ Icc 1 q, same j (fun s => T.P (if i = q then 1 else i+1) s - T.P i s)
    (fun s => T.l i s • T.u i s)
  normal : ∀ i ∈ Icc 1 q, ∀ k, same (j-1)
    (fun s => ⟪T.jump i s,fderiv ℝ (T.P i) s (axis k)⟫) (fun _ => 0)
  pos : ∀ i ∈ Icc 1 q, 0 < T.l i 0
  jump : ∀ i ∈ Icc 1 q, 0 < ‖T.jump i 0‖ ^ 2
  rank : ∀ i ∈ Icc 1 q,
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (T.P i) 0).toLinearMap) = d-1

theorem feasible.smooth (hf : feasible d q j) : ∃ T : Trial d, Valid q j T := by
  obtain ⟨T,ha,hb,hu,hc,hs,ht,hn,hi,h⟩ := hf
  exact ⟨T,ha.smooth.contDiffAt,hb.smooth.contDiffAt,fun i h' => (hu i h').1.smooth.contDiffAt,
    fun i h' => (h i h').1.smooth.contDiffAt,fun i h' => (h i h').2.1.smooth.contDiffAt,
    fun i h' => (hu i h').2,hc,hs,ht,hn,hi,fun i h' => (h i h').2.2.1,
    fun i h' => (h i h').2.2.2.1,fun i h' => (h i h').2.2.2.2.1,
    fun i h' => (h i h').2.2.2.2.2.1,fun i h' => (h i h').2.2.2.2.2.2⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g u v : V k → F}

theorem same.lower (h : same j f g) (hn : n ≤ j) : same n f g :=
  ⟨h.1,fun i hi => h.2 i (hi.trans hn)⟩

theorem same.trans (h : same j f g) (k : same j g u) : same j f u :=
  ⟨h.1.trans k.1,fun i hi => (h.2 i hi).trans (k.2 i hi)⟩

theorem same.replace (h : same j f g) (hu : Match j u f) (hv : Match j v g) : same j u v :=
  hu.eqs.trans (h.trans hv.symm.eqs)

theorem Valid.lower (h : Valid q j T) (hn : n ≤ j) : Valid q n T :=
  ⟨h.a,h.b,h.u,h.P,h.l,fun i hi => (h.unit i hi).lower hn,h.close.lower hn,
    h.angle.lower hn,h.base.lower hn,h.nz,h.invertible,fun i hi => (h.edge i hi).lower hn,
    fun i hi k => (h.normal i hi k).lower (Nat.sub_le_sub_right hn 1),h.pos,h.jump,h.rank⟩

theorem cyclic_mem {i : ℕ} (hi : i ∈ Icc 1 q) :
    (if i = q then 1 else i+1) ∈ Icc 1 q := by
  rw [mem_Icc] at *
  split <;> omega

def truncateTrial (j : ℕ) (T : Trial d) : Trial d where
  a := truncate j T.a
  b := truncate j T.b
  P i := truncate j (T.P i)
  l i := truncate j (T.l i)
  u i := truncate j (T.u i)

end Jet
end Weyl
