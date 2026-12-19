module
public import TwoTermWeylLawLean.R9Ivrii.GraphPosition

/-! ## Reading algebraic dependence of a physical collision from its Taylor graph -/

@[expose] public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {n q : ℕ} {Ω : Set (E (n+1))}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {P u : Z → E (n+1)} {p : Z → State (n+1)} {x : Z}

/-- At this point no nonzero polynomial in the ambient position coordinates
vanishes identically on the full formal graph. -/
def NonalgebraicPatch (Ω : Set (E (n+1))) (a : E (n+1)) : Prop :=
  ∃ e H, LocalGraph Ω a e H ∧ (graphTaylor e H a).nonalgebraic

theorem NonalgebraicPatch.position (h0 : NonalgebraicPatch Ω (P x)) (h : Domain ∞ Ω)
    (v : Vars n → Z) (hp : ContDiffAt ℝ ∞ P x) (hu : ContDiffAt ℝ ∞ u x)
    (hb : ∀ᶠ y in 𝓝 x, P y ∈ frontier Ω) (ht : ⟪normal Ω (P x),u x⟫ ≠ 0)
    (hf : Full (vectorTaylor v x P) (vectorTaylor v x u))
    (hw : vectorTaylor v x u ⬝ᵥ vectorTaylor v x u = 1) :
    AlgebraicIndependent ℝ (vectorTaylor v x P) := by
  obtain ⟨e,H,hg,h0⟩ := h0
  let N := graphNormal e H ∘ horizontal e ∘ P
  have hN : ContDiffAt ℝ ∞ N x := (graphNormal_smooth e hg.smooth).comp x
    ((horizontal_smooth e _).comp x hp)
  apply (Graph.nonalgebraic_iff hf hw (hg.incident v hp hb) _).mp h0
  rw [hg.formal_normal v hp,← taylorAt_inner v hu hN,taylorAt_center]
  intro he
  apply ht
  have hs : normal Ω (P x) = normal Ω (P x) (e none) • N x :=
    (hg.normal_scale h).self_of_nhds hb.self_of_nhds
  rw [hs,real_inner_smul_left,real_inner_comm,he,mul_zero]

theorem NonalgebraicPatch.orbit (h : Domain ∞ Ω) (hp : ContDiffAt ℝ ∞ p x)
    (hs : ∀ᶠ y in 𝓝 x, p y ∈ sectionSpace Ω) (hr : Regular Ω q (p x))
    (v : Vars n → Z) (i : ℕ) (hi : i < q)
    (h0 : NonalgebraicPatch Ω (pos ((B Ω)^[i+1] (p x))))
    (hf : Full (orbitPos Ω p v x (i+1)) (orbitDir Ω p v x i))
    (hw : orbitDir Ω p v x i ⬝ᵥ orbitDir Ω p v x i = 1) :
    AlgebraicIndependent ℝ (orbitPos Ω p v x (i+1)) := by
  obtain ⟨hd,_⟩ := orbitChart_smooth h hp hs hr i hi.le
  obtain ⟨hd',hm'⟩ := orbitChart_smooth h hp hs hr (i+1) hi
  apply NonalgebraicPatch.position (P := pos ∘ orbitChart Ω p (i+1)) (u := vel ∘ orbitChart Ω p i)
    h0 h v (pos_smooth.contDiffAt.comp x hd') (vel_smooth.contDiffAt.comp x hd)
    (hm'.mono fun _ hy => hy.1) _ hf hw
  rw [orbitChart_succ]
  exact (hr.2 i hi).2.ne

end Ivrii
