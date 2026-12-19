module

public import TwoTermWeylLawLean.BulkPatch

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace Weyl.Boundary

variable {d : ℕ} {Ω : Set (V d)} {y : V d}

theorem shift_depth (hΩ : Domain Ω) (hy : y ∈ closure Ω) :
    ∃ (i : Fin d) (c r b : ℝ) (U : Set (V d)), IsOpen U ∧ U ⊆ Ω ∧
      U ∈ 𝓝[Ω] y ∧ 0 < r ∧ 0 < b ∧ ∀ t ∈ Ioc 0 r, ∀ x ∈ closure U, b*t ≤ sd Ω (x + t • c • axis i) := by
  by_cases hin : y ∈ Ω
  · have hp := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hin
    have hh := (Collar.sd_cont Ω).continuousAt (x := y) |>.eventually
      (lt_mem_nhds (half_lt_self hp))
    obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp
      (inter_mem (hΩ.2.2.1.mem_nhds hin) hh)
    refine ⟨⟨0,by have := hΩ.1; omega⟩,0,1,sd Ω y/2,ball y r,isOpen_ball,
      fun x hx => (h (ball_subset_closedBall hx)).1,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hr),
      one_pos,half_pos hp,fun t ht x hx => ?_⟩
    simp only [zero_smul,smul_zero,add_zero]
    exact (mul_le_of_le_one_right (half_pos hp).le ht.2).trans
      (h (closure_ball_subset_closedBall hx)).2.le
  have hy' : y ∈ frontier Ω := ⟨hy,fun h => hin (interior_subset h)⟩
  obtain ⟨i,hi⟩ : ∃ i, normal Ω y i ≠ 0 := by
    by_contra! h
    have hz : normal Ω y = 0 := by ext j; exact h j
    simpa [hz] using normal_norm hΩ hy'
  let c := -normal Ω y i
  let e := c • axis i
  have hp : 0 < fderiv ℝ (sd Ω) y e := by
    have he := Variation.normal_eval Ω y (axis i)
    simp [axis,EuclideanSpace.inner_single_right] at he
    rw [show e = c • axis i from rfl,map_smul,smul_eq_mul]
    have h : fderiv ℝ (sd Ω) y (axis i) = c := by
      unfold c axis
      rw [he,neg_neg]
    rw [h,← sq]
    exact sq_pos_of_ne_zero (neg_ne_zero.mpr hi)
  let a := fderiv ℝ (sd Ω) y e / 2
  have hd : ContDiffAt ℝ 1 (sd Ω) y := (hΩ.2.2.2.2 y hy').of_le (by simp)
  have hc : ContinuousAt (fun x => fderiv ℝ (sd Ω) x e) y :=
    (hd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have ht : Tendsto (fun p : V d × ℝ => p.1 + p.2 • e) (𝓝 (y,0)) (𝓝 y) := by
    simpa using (show Continuous (fun p : V d × ℝ => p.1 + p.2 • e) by fun_prop).tendsto (y,0)
  have hn : ∀ᶠ p : V d × ℝ in 𝓝 (y,0), DifferentiableAt ℝ (sd Ω) (p.1+p.2 • e) ∧
      a ≤ fderiv ℝ (sd Ω) (p.1+p.2 • e) e := by
    filter_upwards [ht.eventually (hd.eventually (by simp)),
      ht.eventually (hc.eventually (lt_mem_nhds (half_lt_self hp)))] with p h₁ h₂
    exact ⟨h₁.differentiableAt one_ne_zero,le_of_lt h₂⟩
  rw [nhds_prod_eq] at hn
  obtain ⟨U,hU,V',hV,h⟩ := mem_prod_iff.mp hn
  obtain ⟨b,hb,hb'⟩ := nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp hV
  refine ⟨i,c,r,a,Ω ∩ ball y b,hΩ.2.2.1.inter isOpen_ball,inter_subset_left,
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hb)),
    hr,half_pos hp,fun t ht x hx => ?_⟩
  have hx' : x ∈ U := hb' (closure_ball_subset_closedBall (closure_mono inter_subset_right hx))
  have hs : 0 ≤ sd Ω x := by
    have hz := closure_mono (show Ω ⊆ {z | 0 ≤ sd Ω z} from fun z hz =>
      ((sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hz).le)
    rw [(isClosed_le continuous_const (Collar.sd_cont Ω)).closure_eq] at hz
    exact hz (closure_mono inter_subset_left hx)
  let f := fun s : ℝ => sd Ω (x + s • e)
  have hm (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt f (fderiv ℝ (sd Ω) (x+s • e) e) s ∧
      a ≤ fderiv ℝ (sd Ω) (x+s • e) e := by
    have hh := @h (x,s) (show (x,s) ∈ U ×ˢ V' from ⟨hx',hr' (by
      simpa [mem_closedBall_zero_iff,abs_of_nonneg hs.1] using hs.2.trans ht.2)⟩)
    have h' : HasDerivAt (fun s : ℝ => x+s • e) e s := by
      simpa using ((hasDerivAt_id' s).smul_const e).const_add x
    have hh' : DifferentiableAt ℝ (sd Ω) (x + s • e) := hh.1
    have he' := hh'.hasFDerivAt.comp_hasDerivAt s h'
    exact ⟨he',hh.2⟩
  have hl := (convex_Icc 0 t).mul_sub_le_image_sub_of_le_deriv
    (f := f) (C := a) (fun s hs => (hm s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (hm s (interior_subset hs)).1.differentiableAt.differentiableWithinAt)
    (fun s hs => (hm s (interior_subset hs)).2.trans_eq (hm s (interior_subset hs)).1.deriv.symm)
    0 (left_mem_Icc.mpr ht.1.le) t (right_mem_Icc.mpr ht.1.le) ht.1.le
  change a*t ≤ f t
  rw [show f 0 = sd Ω x by simp [f],sub_zero] at hl
  linarith

end Weyl.Boundary
