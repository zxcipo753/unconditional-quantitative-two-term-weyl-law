module
public import TwoTermWeylLawLean.R9Ivrii.MixedTable

/-! ## Submersion onto the boundary at every regular collision -/

public section
noncomputable section
open Filter Set InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d q : ℕ} {Ω : Set (E d)} {U : Set (E (2*d-2))} {p : E (2*d-2) → State d}
    {x : E (2*d-2)}

theorem Chart.form_regular (h : Domain ∞ Ω) (hp : Chart ∞ Ω U p)
    (hx : x ∈ U) (hr : Regular Ω q (p x)) :
    (sectionForm (orbitChart Ω p q) x).Nondegenerate := by
  induction q with
  | zero =>
    obtain ⟨V,_,he⟩ := hp.2
    have hm : MapsTo p U (boundaryUnit Ω) := by
      intro y hy
      have hs : p y ∈ sectionSpace Ω ∩ V := he ▸ mem_image_of_mem p hy
      exact ⟨hs.1.1,hs.1.2.1⟩
    exact sectionForm_nondegenerate h rfl hp.1 hm hx hr.1
  | succ i ih =>
    have hd := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)
    obtain ⟨hc,hs⟩ := orbitChart_smooth h hd (hp.section_near hx) hr i (Nat.le_succ i)
    rw [orbitChart_succ,collision_form h hc hs (hr.2 i (Nat.lt_succ_self i))]
    exact ih ⟨hr.1,fun j hj => hr.2 j (by omega)⟩

theorem Chart.position_lift (h : Domain ∞ Ω) (hp : Chart ∞ Ω U p)
    (hx : x ∈ U) (hr : Regular Ω q (p x)) {a : E d}
    (ha : ⟪normal Ω (pos ((B Ω)^[q] (p x))),a⟫ = 0) :
    ∃ u, fderiv ℝ (pos ∘ orbitChart Ω p q) x u = a := by
  let f := orbitChart Ω p q
  let D := fderiv ℝ (pos ∘ f) x
  let G := fderiv ℝ (vel ∘ f) x
  let n := normal Ω (pos (f x))
  let v := vel (f x)
  have hd := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)
  obtain ⟨hc,hs⟩ := orbitChart_smooth h hd (hp.section_near hx) hr q le_rfl
  have hn : ‖n‖ = 1 := h.normal_unit hs.self_of_nhds.1
  have hv : ‖v‖ = 1 := hs.self_of_nhds.2.1
  have hj : Function.Injective (D.prod G) := by
    intro a b he
    have h₁ : D a = D b := congrArg Prod.fst he
    have h₂ : G a = G b := congrArg Prod.snd he
    apply sub_eq_zero.mp
    apply (hp.form_regular h hx hr).1
    intro w
    change ⟪D (a-b),G w⟫ - ⟪D w,G (a-b)⟫ = 0
    simp [map_sub,h₁,h₂]
  have ht (u : E (2*d-2)) : ⟪n,D u⟫ = 0 := by
    rw [real_inner_comm]
    exact boundary_derivative h ((pos_smooth.contDiffAt.comp x hc).differentiableAt (by simp))
      (hs.mono fun _ hy => hy.1) u
  have ht' (u : E (2*d-2)) : ⟪v,G u⟫ = 0 := unit_derivative
    ((vel_smooth.contDiffAt.comp x hc).differentiableAt (by simp))
    (hs.mono fun _ hy => hy.2.1) u
  obtain ⟨u,hu,_⟩ := tangent_pair_onto hn hv rfl hj ht ht' ha (b := 0) (inner_zero_right _)
  exact ⟨u,hu⟩

end Ivrii
