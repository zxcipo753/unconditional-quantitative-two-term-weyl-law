module
public import TwoTermWeylLawLean.R9Ivrii.GraphNormal

/-! ## A physical impact gives a valid formal contact

The absolute contact height and the centered horizontal arguments match
the conventions of SpecGate. The graph series is constructed separately
for each occurrence, including successive visits to a single chart. -/

@[expose] public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {n : ℕ} {Ω : Set (E (n+1))} {e : Axes n} {H : (Fin n → ℝ) → ℝ}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {P u w : Z → E (n+1)} {x : Z}

def graphTaylor (e : Axes n) (H : (Fin n → ℝ) → ℝ) (p : E (n+1)) : Graph n :=
  ⟨e,horizontal e p,taylorAt coordDir (horizontal e p) H⟩

theorem LocalGraph.incident (hg : LocalGraph Ω (P x) e H)
    (v : Vars n → Z) (hp : ContDiffAt ℝ ∞ P x) (hb : ∀ᶠ y in 𝓝 x, P y ∈ frontier Ω) :
    (graphTaylor e H (P x)).Incident (vectorTaylor v x P) := by
  let G := horizontal e ∘ P
  have hG : ContDiffAt ℝ ∞ G x := (horizontal_smooth e _).comp x hp
  have he : (fun y => P y (e none)) =ᶠ[𝓝 x] H ∘ G := by
    filter_upwards [hp.continuousAt.eventually hg.height,hb] with y hy hy'
    exact (hy hy').symm
  refine ⟨taylorArgs_center v x G,?_⟩
  exact (taylorAt_congr v he).trans (taylorAt_comp v hg.smooth hG)

theorem LocalGraph.formal_normal (hg : LocalGraph Ω (P x) e H)
    (v : Vars n → Z) (hp : ContDiffAt ℝ ∞ P x) :
    (graphTaylor e H (P x)).normal (vectorTaylor v x P) =
      vectorTaylor v x (graphNormal e H ∘ horizontal e ∘ P) := by
  let G := horizontal e ∘ P
  have hG : ContDiffAt ℝ ∞ G x := (horizontal_smooth e _).comp x hp
  funext j
  obtain ⟨k,rfl⟩ := e.surjective j
  cases k with
  | none =>
    simp only [Graph.normal,graphTaylor,Equiv.symm_apply_apply,vectorTaylor,
      Function.comp_apply,graphNormal_none,taylorAt_const,map_one]
  | some i =>
    simp only [Graph.normal,graphTaylor,Equiv.symm_apply_apply,vectorTaylor,
      Function.comp_apply,graphNormal_some,taylorAt_partial _ hg.smooth]
    have hd : ContDiffAt ℝ ∞ (dirDiff (coordDir i) H) (G x) := dirDiff_smooth hg.smooth _
    exact (congrArg Neg.neg (taylorAt_comp v hd hG).symm).trans
      (taylorAt_neg v (hd.comp x hG)).symm

theorem formal_contact (h : Domain ∞ Ω) (v : Vars n → Z)
    (hp : ContDiffAt ℝ ∞ P x) (hu : ContDiffAt ℝ ∞ u x) (hw : ContDiffAt ℝ ∞ w x)
    (hb : ∀ᶠ y in 𝓝 x, P y ∈ frontier Ω) (ht : ⟪normal Ω (P x),u x⟫ ≠ 0)
    (hr : ∀ᶠ y in 𝓝 x, w y = reflect (normal Ω (P y)) (u y)) :
    ∃ g : Graph n, g.Incident (vectorTaylor v x P) ∧
      constantCoeff (vectorTaylor v x u ⬝ᵥ g.normal (vectorTaylor v x P)) ≠ 0 ∧
      let N := g.normal (vectorTaylor v x P)
      (N ⬝ᵥ N) • (vectorTaylor v x u - vectorTaylor v x w) =
        (2 * (vectorTaylor v x u ⬝ᵥ N)) • N := by
  obtain ⟨e,H,hg⟩ := h.graph_at hb.self_of_nhds
  let N := graphNormal e H ∘ horizontal e ∘ P
  have hN : ContDiffAt ℝ ∞ N x := (graphNormal_smooth e hg.smooth).comp x
    ((horizontal_smooth e _).comp x hp)
  have hs : ∀ᶠ y in 𝓝 x, normal Ω (P y) = normal Ω (P y) (e none) • N y := by
    filter_upwards [hb,hp.continuousAt.eventually (hg.normal_scale h)] with y hy hy'
    exact hy' hy
  refine ⟨graphTaylor e H (P x),hg.incident v hp hb,?_,?_⟩
  · rw [hg.formal_normal v hp,← taylorAt_inner v hu hN,taylorAt_center]
    intro he
    apply ht
    rw [hs.self_of_nhds,real_inner_smul_left,real_inner_comm,he,mul_zero]
  · rw [hg.formal_normal v hp]
    apply vectorTaylor_reflection v hu hw hN
    filter_upwards [hb,hs,hr] with y hy hy' hy''
    rw [hy'']
    exact scaled_reflect (h.normal_unit hy) hy'

end Ivrii
