module

public import TwoTermWeylLawLean.Critical
public import TwoTermWeylLawLean.Transverse
public import TwoTermWeylLawLean.Symplectic

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Variation

/-! Linearization of a branch, keeping the speed free. Velocities are
scaled by a common factor and flight times by its reciprocal. -/

variable {d : ℕ} {Ω : Set (V d)} {p : Phase d}
  {P U : Phase d → V d}

def variation (P U : Phase d → V d) (p a : Phase d) : Phase d :=
  (fderiv ℝ P p a,fderiv ℝ U p a)

def Motion (Ω : Set (V d)) (p : Phase d) (P U : Phase d → V d) : Prop :=
  ContDiffAt ℝ 1 P p ∧ ContDiffAt ℝ 1 U p ∧
  ∀ a b : Phase d, ⟪a.2,p.2⟫ = 0 → ⟪b.2,p.2⟫ = 0 →
    Chain Ω a b (variation P U p a) (variation P U p b)

theorem initial_motion (Ω : Set (V d)) (p : Phase d) :
    Motion Ω p Prod.fst Prod.snd := by
  refine ⟨contDiffAt_fst,contDiffAt_snd,?_⟩
  intro a b _ _
  simp only [variation,hasFDerivAt_fst.fderiv,hasFDerivAt_snd.fderiv]
  exact Chain.start

theorem Motion.move (h : Motion Ω p P U) {l : Phase d → ℝ} (hl : ContDiffAt ℝ 1 l p)
    (hs : ∀ a : Phase d, ⟪a.2,p.2⟫ = 0 → ⟪fderiv ℝ U p a,U p⟫ = 0) :
    Motion Ω p (P + l • U) U := by
  have hd := (h.1.differentiableAt one_ne_zero).hasFDerivAt.add
    ((hl.differentiableAt one_ne_zero).hasFDerivAt.smul
      (h.2.1.differentiableAt one_ne_zero).hasFDerivAt)
  have he (a : Phase d) : variation (P + l • U) U p a =
      drift (U p) (l p) (fderiv ℝ l p a) (variation P U p a) := by
    simp only [variation,hd.fderiv,drift]
    rw [add_comm (l p • _),add_assoc]
    rfl
  refine ⟨h.1.add (hl.smul h.2.1),h.2.1,?_⟩
  intro a b ha hb
  rw [he,he]
  exact (h.2.2 a b ha hb).flight _ _ _ _ (hs a ha) (hs b hb)

theorem Motion.turn (h : Motion Ω p P U) (hΩ : Domain Ω)
    (hy : P p ∈ frontier Ω)
    (ht : ∀ a, ⟪normal Ω (P p),fderiv ℝ P p a⟫ = 0) :
    Motion Ω p P (fun z => reflect (normal Ω (P z)) (U z)) := by
  let N := normal Ω ∘ P
  let r := fun z => 2 * ⟪U z,N z⟫
  have hN : ContDiffAt ℝ 1 N p := (normal_C1 hΩ hy).comp _ h.1
  have hr : ContDiffAt ℝ 1 r p := contDiffAt_const.mul (h.2.1.inner ℝ hN)
  have dn := ((normal_C1 hΩ hy).differentiableAt one_ne_zero).hasFDerivAt.comp p
    (h.1.differentiableAt one_ne_zero).hasFDerivAt
  have hd := (h.2.1.differentiableAt one_ne_zero).hasFDerivAt.sub
    ((hr.differentiableAt one_ne_zero).hasFDerivAt.smul dn)
  have he (a : Phase d) : variation P (U - r • (normal Ω ∘ P)) p a =
      bounce Ω (P p) (r p) (fderiv ℝ r p a) (variation P U p a) := by
    simp only [variation,hd.fderiv,bounce]
    rw [add_comm, ← sub_sub]
    rfl
  change Motion Ω p P (U - r • (normal Ω ∘ P))
  refine ⟨h.1,h.2.1.sub (hr.smul hN),?_⟩
  intro a b ha hb
  rw [he,he]
  exact (h.2.2 a b ha hb).reflection _ hy _ _ _ (ht a) (ht b)

end Variation
end Weyl
