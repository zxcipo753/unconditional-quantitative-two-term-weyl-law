module
public import TwoTermWeylLawLean.R9Ivrii.HeightRank

/-! ## Taylor contacts retaining a high-rank local graph chart -/

@[expose] public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {n q : ℕ} {Ω : Set (E (n+1))}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {P u w : Z → E (n+1)} {p : Z → State (n+1)} {x : Z}

/-- The derivatives of one smooth boundary graph, expanded at the
given point, contain independent families of every finite size. -/
def InfinitePatch (Ω : Set (E (n+1))) (p : E (n+1)) : Prop :=
  ∃ e H, LocalGraph Ω p e H ∧ (graphTaylor e H p).infiniteRank

theorem ranked_contact (h : Domain ∞ Ω) (v : Vars n → Z)
    (hp : ContDiffAt ℝ ∞ P x) (hu : ContDiffAt ℝ ∞ u x) (hw : ContDiffAt ℝ ∞ w x)
    (hb : ∀ᶠ y in 𝓝 x, P y ∈ frontier Ω) (ht : ⟪normal Ω (P x),u x⟫ ≠ 0)
    (hr : ∀ᶠ y in 𝓝 x, w y = reflect (normal Ω (P y)) (u y)) :
    ∃ g : Graph n, (InfinitePatch Ω (P x) → g.infiniteRank) ∧ g.Incident (vectorTaylor v x P) ∧
      constantCoeff (vectorTaylor v x u ⬝ᵥ g.normal (vectorTaylor v x P)) ≠ 0 ∧
      let N := g.normal (vectorTaylor v x P)
      (N ⬝ᵥ N) • (vectorTaylor v x u - vectorTaylor v x w) =
        (2 * (vectorTaylor v x u ⬝ᵥ N)) • N := by
  obtain ⟨e,H,hg,hh⟩ : ∃ e H, LocalGraph Ω (P x) e H ∧
      (InfinitePatch Ω (P x) → (graphTaylor e H (P x)).infiniteRank) := by
    by_cases hrank : InfinitePatch Ω (P x)
    · obtain ⟨e,H,hg,hrank⟩ := hrank
      exact ⟨e,H,hg,fun _ => hrank⟩
    obtain ⟨e,H,hg⟩ := h.graph_at hb.self_of_nhds
    exact ⟨e,H,hg,fun ht' => (hrank ht').elim⟩
  let N := graphNormal e H ∘ horizontal e ∘ P
  have hN : ContDiffAt ℝ ∞ N x := (graphNormal_smooth e hg.smooth).comp x
    ((horizontal_smooth e _).comp x hp)
  have hs : ∀ᶠ y in 𝓝 x, normal Ω (P y) = normal Ω (P y) (e none) • N y := by
    filter_upwards [hb,hp.continuousAt.eventually (hg.normal_scale h)] with y hy hy'
    exact hy' hy
  refine ⟨graphTaylor e H (P x),hh,hg.incident v hp hb,?_,?_⟩
  · rw [hg.formal_normal v hp,← taylorAt_inner v hu hN,taylorAt_center]
    intro he
    apply ht
    rw [hs.self_of_nhds,real_inner_smul_left,real_inner_comm,he,mul_zero]
  · rw [hg.formal_normal v hp]
    apply vectorTaylor_reflection v hu hw hN
    filter_upwards [hb,hs,hr] with y hy hy' hy''
    rw [hy'']
    exact scaled_reflect (h.normal_unit hy) hy'

theorem ranked_orbit_contact (h : Domain ∞ Ω) (hp : ContDiffAt ℝ ∞ p x)
    (hs : ∀ᶠ y in 𝓝 x, p y ∈ sectionSpace Ω) (hr : Regular Ω q (p x))
    (v : Vars n → Z) (i : ℕ) (hi : i < q) :
    ∃ g : Graph n, (InfinitePatch Ω (pos ((B Ω)^[i+1] (p x))) → g.infiniteRank) ∧
      g.Incident (orbitPos Ω p v x (i+1)) ∧
      constantCoeff (orbitDir Ω p v x i ⬝ᵥ g.normal (orbitPos Ω p v x (i+1))) ≠ 0 ∧
      let N := g.normal (orbitPos Ω p v x (i+1))
      (N ⬝ᵥ N) • (orbitDir Ω p v x i - orbitDir Ω p v x (i+1)) =
        (2 * (orbitDir Ω p v x i ⬝ᵥ N)) • N := by
  obtain ⟨hd,_⟩ := orbitChart_smooth h hp hs hr i hi.le
  obtain ⟨hd',hm'⟩ := orbitChart_smooth h hp hs hr (i+1) hi
  apply ranked_contact (P := pos ∘ orbitChart Ω p (i+1)) h v (pos_smooth.contDiffAt.comp x hd')
    (vel_smooth.contDiffAt.comp x hd) (vel_smooth.contDiffAt.comp x hd')
    (hm'.mono fun _ hy => hy.1)
  · rw [orbitChart_succ]
    exact (hr.2 i hi).2.ne
  · rw [orbitChart_succ]
    exact Eventually.of_forall fun _ => rfl

theorem ranked_orbit_valid (h : Domain ∞ Ω) (hp : ContDiffAt ℝ ∞ p x)
    (hs : ∀ᶠ y in 𝓝 x, p y ∈ sectionSpace Ω) (hr : Regular Ω q (p x))
    (v : Vars n → Z) (hf : Full (vectorTaylor v x (pos ∘ p)) (vectorTaylor v x (vel ∘ p)))
    (hq : 0 < q) :
    ∃ A : Ivrii.Formal.Path n, Valid q A ∧ A.p = orbitPos Ω p v x ∧ A.u = orbitDir Ω p v x ∧
      (∀ i < q, 0 < constantCoeff (A.travel i)) ∧
      ∀ i < q, InfinitePatch Ω (pos ((B Ω)^[i+1] (p x))) → (A.graph i).infiniteRank := by
  classical
  let k := fun i => if i < q then i else 0
  have hk (i : ℕ) : k i < q := by unfold k; split <;> assumption
  choose g hg using fun i => ranked_orbit_contact h hp hs hr v (k i) (hk i)
  refine ⟨⟨orbitPos Ω p v x,orbitDir Ω p v x,orbitTime Ω p v x,g⟩,?_,rfl,rfl,?_,?_⟩
  · refine ⟨hf,orbit_unit h hp hs hr v,orbit_line h hp hs hr v,?_,?_,?_⟩
    · intro i hi
      simpa only [k,ite_eq_left hi] using (hg i).2.1
    · intro i hi
      simpa only [k,ite_eq_left hi] using (hg i).2.2.1
    · intro i hi
      simpa only [k,ite_eq_left hi] using (hg i).2.2.2
  · intro i hi
    change 0 < constantCoeff (orbitTime Ω p v x i)
    rw [orbitTime,taylorAt_center]
    exact (hr.2 i hi).1.positive

  · intro i hi
    simpa only [k,ite_eq_left hi] using (hg i).1

end Ivrii
