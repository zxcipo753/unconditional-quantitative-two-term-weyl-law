module

public import TwoTermWeylLawLean.BulkGraph

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
open Dirichlet

variable {d : ℕ} {U : Set (V d)}

theorem test_norm {φ : Func d} (hφ : MemLp φ 2 (dx U)) :
    ‖test U φ‖^2 = ∫ x in U, ‖φ x‖^2 := by
  rw [← L2_sq,test,dite_eq_left hφ]
  apply integral_congr_ae
  filter_upwards [hφ.star.coeFn_toLp] with x hx
  simp [hx]

def probes (U : Set (V d)) : Submodule ℂ (Space U) where
  carrier := {v | ∃ φ : Func d, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ U ∧ ⇑v =ᵐ[dx U] φ}
  zero_mem' := ⟨0,contDiff_const,by simp,Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro u v ⟨φ,hφ,hs,he⟩ ⟨ψ,hψ,ht,hf⟩
    refine ⟨φ+ψ,hφ.add hψ,?_,(Lp.coeFn_add _ _).trans (he.add hf)⟩
    apply Subset.trans _ (union_subset hs ht)
    apply closure_minimal _ ((isClosed_tsupport φ).union (isClosed_tsupport _))
    intro x hx
    by_contra hn
    have h := not_or.mp (show ¬(x ∈ tsupport φ ∨ x ∈ tsupport ψ) from hn)
    apply hx
    rw [Pi.add_apply,image_eq_zero_of_notMem_tsupport h.1,
      image_eq_zero_of_notMem_tsupport h.2,zero_add]
  smul_mem' := by
    rintro a u ⟨φ,hφ,hs,he⟩
    refine ⟨a • φ,contDiff_const.smul hφ,?_,(Lp.coeFn_smul _ _).trans ?_⟩
    · apply Subset.trans _ hs
      apply closure_minimal _ (isClosed_tsupport _)
      intro x hx
      by_contra h
      exact hx (by simp [image_eq_zero_of_notMem_tsupport h])
    · filter_upwards [he] with x hx
      simp [hx]

theorem probes_dense (ho : IsOpen U) (hb : Bornology.IsBounded U) :
    Dense (probes U : Set (Space U)) := by
  have := finite_dx hb
  have he : (probes U)ᗮ = ⊥ := by
    apply bot_unique
    intro u hu
    apply (Submodule.mem_bot _).mpr
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
    have hi : IntegrableOn (⇑u) U := (Lp.memLp u).integrable (by norm_num)
    apply (ae_restrict_iff' ho.measurableSet).mpr
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
    intro g hg _ hs
    let φ : Func d := fun x => g x
    have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hg
    have hf := bounded_memLp ho hb hφ.continuous
    have hv : hf.toLp φ ∈ probes U := ⟨φ,hφ,
      (tsupport_comp_subset (g := Complex.ofReal) rfl g).trans hs,hf.coeFn_toLp⟩
    have h := (probes U).inner_right_of_mem_orthogonal hv hu
    rw [inner_pair, pair_congr EventuallyEq.rfl hf.coeFn_toLp] at h
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)])]
    simpa [φ,dx,pair,← Complex.coe_smul,smul_eq_mul,mul_comm] using h
  have hh : (probes U).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,he]; simp
  intro x
  change x ∈ (probes U).topologicalClosure
  rw [hh]
  trivial

theorem probe_bound (ho : IsOpen U) (hb : Bornology.IsBounded U) {f : Func d}
    (hf : MemLp f 2 (dx U)) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ φ : Func d, ContDiff ℝ ∞ φ → tsupport φ ⊆ U →
      ‖∫ x in U, f x * φ x‖ ≤ A * ‖test U φ‖) :
    (∫ x in U, ‖f x‖^2) ≤ A^2 := by
  let v := hf.toLp f
  have hl (x : Space U) : ‖⟪x,v⟫‖ ≤ A * ‖x‖ := by
    refine closure_minimal (t := {w | ‖⟪w,v⟫‖ ≤ A * ‖w‖}) ?_
      (isClosed_le (by fun_prop) (by fun_prop)) (probes_dense ho hb x)
    rintro w ⟨φ,hφ,hs,he⟩
    let ψ := Complex.conjCLE.toContinuousLinearMap ∘ φ
    have hψ : ContDiff ℝ ∞ ψ := Complex.conjCLE.toContinuousLinearMap.contDiff.comp hφ
    have hm := bounded_memLp ho hb hψ.continuous
    have he' : w = test U ψ := by
      rw [test,dite_eq_left hm]
      apply Lp.ext
      refine he.trans (EventuallyEq.trans ?_ hm.star.coeFn_toLp.symm)
      filter_upwards with y
      simp [ψ]
    change ‖⟪w,v⟫‖ ≤ A * ‖w‖
    have ht : (∫ y, v y * ψ y ∂dx U) = ∫ y in U, f y * ψ y :=
      integral_congr_ae (hf.coeFn_toLp.mul EventuallyEq.rfl)
    rw [he',test_eq hm,ht]
    exact h ψ hψ ((tsupport_comp_subset (g := Complex.conjCLE.toContinuousLinearMap)
      (map_zero _) φ).trans hs)
  have hv : ‖v‖ ≤ A := by
    have hh := hl v
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq] at hh
    rcases (norm_nonneg v).eq_or_lt with he|hp
    · exact he.symm.le.trans ha
    exact le_of_mul_le_mul_right hh hp
  refine le_trans (b := ‖v‖^2) ?_ (pow_le_pow_left₀ (norm_nonneg _) hv 2)
  rw [← L2_sq]
  exact (integral_congr_ae (hf.coeFn_toLp.symm.mono fun _ hx =>
    congrArg (fun z : ℂ => ‖z‖^2) hx)).le

end Weyl.Boundary
