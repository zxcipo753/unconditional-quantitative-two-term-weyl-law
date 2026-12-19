module

public import TwoTermWeylLawLean.FlatSection

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {Ω : Set (V d)} {x : Logbook d} {q : ℕ} {C : Slice d}

def realization (Ω : Set (V d)) (x : Logbook d) (C : Slice d) : Trial d where
  P i s := C.O (trail Ω x C i s).1
  u i s := ‖(C.z s).2‖⁻¹ • C.O (trail Ω x C i s).2
  l i s := ‖(C.z s).2‖ * Triangle.branchTime Ω x i (C.z s)
  a := C.a
  b := C.b

theorem SliceAt.nonzero {p : Phase d} (hc : SliceAt p C) (s : Lines d) : (C.z s).2 ≠ 0 := by
  intro h
  exact hc.scale s (by rw [h,map_zero,map_zero])

theorem SliceAt.norm {p : Phase d} (hc : SliceAt p C) (s : Lines d) :
    ContDiffAt ℝ ∞ (fun t => ‖(C.z t).2‖) s :=
  hc.smooth.snd.contDiffAt.norm ℝ (hc.nonzero s)

theorem SliceAt.inv {p : Phase d} (hc : SliceAt p C) :
    ContDiffAt ℝ ∞ (fun t => ‖(C.z t).2‖⁻¹) 0 :=
  (hc.norm 0).inv (norm_ne_zero_iff.mpr (hc.nonzero 0))

theorem Cycle.at_pos (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (i : ℕ) (hi : i ≤ q+1) : ContDiffAt ℝ ∞ ((realization Ω x C).P i) 0 :=
  C.O.contDiff.contDiffAt.comp 0 (h.trail_diff hΩ hc i hi).fst

theorem Cycle.at_vel (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (i : ℕ) (hi : i ≤ q) : ContDiffAt ℝ ∞ ((realization Ω x C).u i) 0 :=
  hc.inv.smul (C.O.contDiff.contDiffAt.comp 0 (h.trail_diff hΩ hc i (by omega)).snd)

theorem Cycle.at_len (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (i : ℕ) (hi : i ≤ q) : ContDiffAt ℝ ∞ ((realization Ω x C).l i) 0 := by
  have ht : ContDiffAt ℝ ∞ (Triangle.branchTime Ω x i) (C.z 0) := by
    rw [hc.zero]
    exact (h.time hΩ i hi).1
  exact (hc.norm 0).mul (ht.comp 0 hc.smooth.contDiffAt)

theorem Cycle.positive (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (i : ℕ) (hi : i ∈ Icc 1 q) : 0 < (realization Ω x C).l i 0 := by
  apply mul_pos (norm_pos_iff.mpr (hc.nonzero 0))
  rw [hc.zero,(h.time hΩ i hi.2).2]
  exact h.pos i hi

theorem Cycle.unit (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (i : ℕ) (hi : i ≤ q) (j : ℕ) :
    let T := realization Ω x C
    same j (fun s => ⟪T.u i s,T.u i s⟫) (fun _ => 1) := by
  have ht := h.at_vel hΩ hc i hi
  apply (Match.germ (ht.inner ℝ ht) _).eqs
  filter_upwards [hc.tend.eventually (h.speed hΩ i (by omega))] with s hs
  change ⟪(realization Ω x C).u i s,(realization Ω x C).u i s⟫ = 1
  rw [real_inner_self_eq_norm_sq]
  have hn := norm_pos_iff.mpr (hc.nonzero s)
  simp only [realization,trail,Function.comp_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hn),LinearIsometryEquiv.norm_map,hs,inv_mul_cancel₀ hn.ne',one_pow]

theorem Cycle.close (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (hf : Flat Ω q j x) :
    same j ((realization Ω x C).u q) ((realization Ω x C).u 0) :=
  ((Match.refl hc.inv).smul ((h.match_incoming hΩ hc hf).map
    (A := C.O) C.O.contDiff.contDiffAt)).eqs

theorem Cycle.contact_match (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (hf : Flat Ω q j x) :
    Match j ((realization Ω x C).P (q+1)) ((realization Ω x C).P 1) :=
  ((h.match_trail hΩ hc hf).map (A := Prod.fst) contDiffAt_fst).map
    (A := C.O) C.O.contDiff.contDiffAt

end Jet
end Weyl
