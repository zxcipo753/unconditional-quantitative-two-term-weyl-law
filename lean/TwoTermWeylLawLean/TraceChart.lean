module

public import TwoTermWeylLawLean.TraceUnique
public import TwoTermWeylLawLean.ContactGerm

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace Weyl.Boundary

variable {n : ℕ} {Ω : Set (V (n+1))} {y : V (n+1)}

/-- The sup norm on the parameter plane gives exactly Lebesgue measure
for the diameter convention of Hausdorff measure. -/
abbrev Plane (n : ℕ) := Fin n → ℝ

def proj (i : Fin (n+1)) : V (n+1) →L[ℝ] Plane n :=
  ContinuousLinearMap.pi fun j => EuclideanSpace.proj (i.succAbove j)

theorem proj_axis (i : Fin (n+1)) : proj i (axis i) = 0 := by
  ext j
  change axis i (i.succAbove j) = 0
  simp [axis,EuclideanSpace.single,Fin.succAbove_ne]

theorem proj_eq {x z : V (n+1)} {i : Fin (n+1)} (h : proj i x = proj i z) :
    x + (z i - x i) • axis i = z := by
  ext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl|⟨j,rfl⟩
  · simp [axis]
  · have he : x (i.succAbove j) = z (i.succAbove j) := congrFun h j
    simp [axis,EuclideanSpace.single,Fin.succAbove_ne,he]

set_option maxHeartbeats 600000 in
theorem chart (hΩ : Domain Ω) (hy : y ∈ frontier Ω) :
    ∃ (i : Fin (n+1)) (K : Set (V (n+1))) (a ρ : ℝ), IsCompact K ∧ K ⊆ frontier Ω ∧
      0 < a ∧ 0 < ρ ∧ InjOn (proj i) K ∧
      (∀ x ∈ K, a ≤ ‖weight Ω i x‖) ∧
      frontier Ω ∩ closedBall y ρ ⊆ K ∧
      proj i '' closedBall y ρ ⊆ proj i '' K := by
  obtain ⟨i,hi⟩ : ∃ i, normal Ω y i ≠ 0 := by
    by_contra! h
    have hz : normal Ω y = 0 := by ext j; exact h j
    simpa [hz] using normal_norm hΩ hy
  obtain ⟨l,hl,he,hg⟩ := Variation.implicit_hit (P := id) (U := fun _ => axis i)
    (p := y) (s := 0) hΩ contDiffAt_id contDiffAt_const (by simpa)
      (by simpa [axis,EuclideanSpace.inner_single_left] using hi)
  have hg' : ∀ᶠ x : V (n+1) × ℝ in 𝓝 (y,0), sd Ω (x.1 + x.2 • axis i) = 0 ↔
      l x.1 = x.2 := hg
  have hp : 0 < ‖normal Ω y i‖ := norm_pos_iff.mpr hi
  let a := ‖normal Ω y i‖ / 2
  have ha : ∀ᶠ x in 𝓝 y, a ≤ ‖weight Ω i x‖ := by
    have hc := ((PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) i).continuousAt.comp
      (normal_continuous hΩ hy)).norm
    filter_upwards [hc.eventually (lt_mem_nhds (half_lt_self hp))] with x hx
    rw [weight,Complex.norm_real]
    exact le_of_lt hx
  have ht : Tendsto (fun p : V (n+1) × V (n+1) => (p.1,p.2 i - p.1 i))
      (𝓝 (y,y)) (𝓝 (y,0)) := by
    simpa using (show Continuous (fun p : V (n+1) × V (n+1) => (p.1,p.2 i - p.1 i))
      by fun_prop).tendsto (y,y)
  have hh : ∀ᶠ p : V (n+1) × V (n+1) in 𝓝 (y,y),
      sd Ω (p.1 + (p.2 i - p.1 i) • axis i) = 0 ↔ l p.1 = p.2 i - p.1 i :=
    ht.eventually hg'
  rw [nhds_prod_eq] at hh
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp hh
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem ha (inter_mem hA hB))
  let K := frontier Ω ∩ closedBall y r
  have hj : InjOn (proj i) K := by
    intro x hx z hz h
    have h1 : sd Ω (x + (z i - x i) • axis i) = 0 ↔ l x = z i - x i :=
      @hAB (x,z) (show (x,z) ∈ A ×ˢ B from ⟨(hr' hx.2).2.1,(hr' hz.2).2.2⟩)
    have h2 : sd Ω (x + (x i - x i) • axis i) = 0 ↔ l x = x i - x i :=
      @hAB (x,x) (show (x,x) ∈ A ×ˢ B from ⟨(hr' hx.2).2.1,(hr' hx.2).2.2⟩)
    rw [proj_eq h,sd_boundary hz.1] at h1
    simp only [sub_self,zero_smul,add_zero,sd_boundary hx.1] at h2
    have h0 := (h1.mp rfl).symm.trans (h2.mp trivial)
    simpa [h0] using proj_eq h
  have ht' : Tendsto (fun x => (x,l x)) (𝓝 y) (𝓝 (y,0)) := by
    rw [← he]; exact tendsto_id.prodMk_nhds hl.continuousAt
  have ht'' : Tendsto (fun x => x + l x • axis i) (𝓝 y) (𝓝 y) := by
    simpa [he] using! (continuousAt_id.add (hl.continuousAt.smul
      (continuousAt_const (y := axis i)))).tendsto
  obtain ⟨ρ,hρ,hs⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (closedBall_mem_nhds y hr)
    (inter_mem (ht'.eventually hg') (ht'' (closedBall_mem_nhds y hr))))
  refine ⟨i,K,a,ρ,(isCompact_closedBall y r).inter_left isClosed_frontier,
    inter_subset_left,half_pos hp,hρ,hj,fun x hx => (hr' hx.2).1,
    fun x hx => ⟨hx.1,(hs hx.2).1⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨x + l x • axis i,⟨Jet.frontier_of_sd hΩ ((hs hx).2.1.mpr rfl),(hs hx).2.2⟩,?_⟩
  simp [proj_axis]

theorem smooth_height {K : Set (V (n+1))} {i : Fin (n+1)}
    (hk : IsCompact K) (hj : InjOn (proj i) K) {r : ℝ} (hr : 0 < r) :
    ∃ H : Plane n → ℝ, ContDiff ℝ ∞ H ∧ ∀ x ∈ K, |x i - H (proj i x)| ≤ r := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let p := fun x : K => proj i x
  have hp : Topology.IsClosedEmbedding p :=
    ((proj i).continuous.comp continuous_subtypeVal).isClosedEmbedding
      (fun x z h => Subtype.ext (hj x.property z.property h))
  obtain ⟨f,hf⟩ := ContinuousMap.exists_extension' hp
    (⟨fun x : K => x.val i,by fun_prop⟩ : C(K,ℝ))
  obtain ⟨H,hH,h,_⟩ := f.continuous.exists_contDiff_approx ⊤
    (ε := fun _ => r) continuous_const (fun _ => hr)
  refine ⟨H,hH,fun x hx => ?_⟩
  have he : f (proj i x) = x i := congrFun hf ⟨x,hx⟩
  rw [← Real.dist_eq,← he]
  simpa [dist_comm] using (h (proj i x)).le

end Weyl.Boundary
