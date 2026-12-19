module

public import TwoTermWeylLawLean.JetAffine

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

theorem same_of_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : V k → F} (h : ∀ s, f s = g s) : same j f g := by
  rw [funext h]
  exact ⟨rfl,fun _ _ => rfl⟩

theorem affine_unit (L : V k →L[ℝ] V d) (e : V d) (he : ⟪e,e⟫ = 1)
    (hL : ∀ x, ⟪e,L x⟫ = 0) :
    same 1 (fun s => ⟪L s + e,L s + e⟫) (fun _ => 1) := by
  apply same.one (by simp only [map_zero,zero_add,he])
  have ht := (L.hasFDerivAt (x := 0)).add_const e
  rw [(ht.inner ℝ ht).fderiv,(hasFDerivAt_const (1 : ℝ) (0 : V k)).fderiv]
  ext1 x
  change ⟪L 0 + e,L x⟫ + ⟪L x,L 0 + e⟫ = 0
  rw [map_zero,zero_add,hL,real_inner_comm e (L x),hL,zero_add]

def lifted (L : V k →L[ℝ] V (d-1)) (hd : 1 ≤ d) (s : V k) :=
  horizontal d (L s) + vertical hd

theorem lifted_poly (L : V k →L[ℝ] V (d-1)) (hd : 1 ≤ d) :
    polyV 1 (lifted L hd) := polyV_affine ((horizontal d).comp L) _

theorem lifted_unit (L : V k →L[ℝ] V (d-1)) (hd : 1 ≤ d) :
    same 1 (fun s => ⟪lifted L hd s,lifted L hd s⟫) (fun _ => 1) := by
  exact affine_unit ((horizontal d).comp L) (vertical hd)
    ((vertical_dot hd _).trans (rear_vertical hd))
    (fun x => (vertical_dot hd _).trans (rear_horizontal (L x)))

theorem horizontal_normal (L : V k →L[ℝ] V (d-1)) (b : V d) (hd : 1 ≤ d)
    (x : V k) :
    ⟪vertical hd,fderiv ℝ (fun s => horizontal d (L s) + b) 0 x⟫ = 0 := by
  have ht : HasFDerivAt (fun s => horizontal d (L s) + b) ((horizontal d).comp L) 0 :=
    ((horizontal d).comp L).hasFDerivAt.add_const b
  rw [ht.fderiv,vertical_dot,ContinuousLinearMap.comp_apply,rear_horizontal]

theorem horizontal_full (L : V k →L[ℝ] V (d-1)) (b : V d)
    (hl : Function.Surjective L) :
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun s => horizontal d (L s) + b) 0).toLinearMap) = d-1 := by
  have ht : HasFDerivAt (fun s => horizontal d (L s) + b) ((horizontal d).comp L) 0 :=
    ((horizontal d).comp L).hasFDerivAt.add_const b
  rw [ht.fderiv,horizontal_rank hl]

theorem split_lines (d : ℕ) :
    ∃ a b : Lines d →L[ℝ] V (d-1),
      Function.Bijective (fderiv ℝ (fun s => (a s,b s)) 0) ∧
      Function.Surjective b ∧ Function.Surjective (b-a) := by
  let T : Lines d ≃L[ℝ] V (d-1) × V (d-1) := ContinuousLinearEquiv.ofFinrankEq (by
    simp only [Lines,V,Module.finrank_prod,finrank_euclideanSpace_fin,two_mul])
  let a := (ContinuousLinearMap.fst ℝ (V (d-1)) (V (d-1))).comp T.toContinuousLinearMap
  let b := (ContinuousLinearMap.snd ℝ (V (d-1)) (V (d-1))).comp T.toContinuousLinearMap
  have h (y : V (d-1)) : ∃ x, a x = 0 ∧ b x = y := by
    obtain ⟨x,hx⟩ := T.surjective (0,y)
    exact ⟨x,congrArg Prod.fst hx,congrArg Prod.snd hx⟩
  refine ⟨a,b,?_,?_,?_⟩
  · have ht : HasFDerivAt (fun s => (a s,b s)) T.toContinuousLinearMap 0 :=
      T.toContinuousLinearMap.hasFDerivAt
    rw [ht.fderiv]
    exact T.bijective
  · intro y
    obtain ⟨x,_,hx⟩ := h y
    exact ⟨x,hx⟩
  · intro y
    obtain ⟨x,ha,hb⟩ := h y
    exact ⟨x,by change b x - a x = y; rw [ha,hb,sub_zero]⟩

end Jet
end Weyl
