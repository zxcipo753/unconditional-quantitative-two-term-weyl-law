module
public import TwoTermWeylLawLean.StrainBudget

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

variable {S : Spectrum d}

theorem large_component (hΩ : Domain Ω) (v : Fin d → graph Ω) :
    ∃ i, size v ≤ d * ‖incl Ω (v i)‖^2 := by
  have : Nonempty (Fin d) := ⟨⟨0,by have := hΩ.1; omega⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖incl Ω (v j)‖^2) Finset.univ_nonempty
  refine ⟨i,?_⟩
  simpa only [size,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum hi

theorem detection (hΩ : Domain Ω) (hs : BasisFor Ω (frontier Ω) 0 S) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ r : ℝ in atTop, ∃ k : V d → ℝ, ContDiff ℝ ∞ k ∧
      ∀ u : VectorField d, (∀ i, H1 Ω (u.entry i)) → 0 < velocityMass Ω u →
        strain Ω u ≤ r^2 * velocityMass Ω u →
        ∃ i, ∃ j ∈ below S .closed (F*r),
          pair Ω (scaleField k (u.entry i)).f (S.φ j).f ≠ 0 := by
  obtain ⟨C,a,hC,ha,h⟩ := absorb hΩ
  obtain ⟨L,hL,hcut⟩ := inner_cut hΩ
  obtain ⟨w,hw,he,ho,ht⟩ := lift_modes hΩ hs
  let H := (d:ℝ) * (3 * (16 + 8*(L/a)^2))
  have hd : (0:ℝ) < d := by exact_mod_cast (by have := hΩ.1; omega : 0 < d)
  have hH : 0 < H := by unfold H; positivity
  let F := Real.sqrt (H*C*d)
  refine ⟨F,by unfold F; positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with r hr hp
  obtain ⟨k,hk,hk',hz,he',hl⟩ := hcut (a/r) (by positivity)
  refine ⟨k,hk,fun u hu hm hs' => ?_⟩
  let v := cut hΩ hu hk hz
  obtain ⟨i,hi⟩ := large_component hΩ v
  have hh : velocityMass Ω u ≤ C * (d * ‖incl Ω (v i)‖^2) :=
    (hr hu hk hz he' hs').trans (mul_le_mul_of_nonneg_left hi hC.le)
  have hv : 0 < ‖incl Ω (v i)‖^2 := by
    by_contra! hn
    exact hm.not_ge (hh.trans (mul_nonpos_of_nonneg_of_nonpos hC.le
      (mul_nonpos_of_nonneg_of_nonpos hd.le hn)))
  have hc : ‖v i‖^2 ≤ ((F*r)^2+1)*‖incl Ω (v i)‖^2 := by
    apply (graph_budget hΩ hu hk hz hk' hl i).trans
    rw [mul_pow,show F^2 = H*C*d from Real.sq_sqrt (by positivity),add_mul,one_mul,add_comm]
    refine add_le_add ?_ le_rfl
    calc
      _ ≤ (d:ℝ) * (3 * (16*(r^2*velocityMass Ω u) +
          8*(L/(a/r))^2*velocityMass Ω u)) := by gcongr
      _ = H*r^2 * velocityMass Ω u := by unfold H; field_simp
      _ ≤ H*r^2 * (C * (d * ‖incl Ω (v i)‖^2)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  obtain ⟨j,hj,hj'⟩ := low_projection hw ho ht (v i) hv (c := .closed) (t := F*r) hc
  refine ⟨i,j,hj,?_⟩
  rw [inner_pair,pair_congr (cut_eq hΩ hu hk hz i) (he j)] at hj'
  exact hj'

end Weyl.Strain
