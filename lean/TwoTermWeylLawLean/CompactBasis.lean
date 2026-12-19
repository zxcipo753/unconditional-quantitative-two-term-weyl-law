module

public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter Metric Module
open scoped ComplexInnerProductSpace Topology

namespace Weyl.Dirichlet

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {ι : Type}

/-- Compactness and Bessel's inequality force the images of any orthonormal
family to vanish along the cofinite filter, with arbitrary index type. -/
theorem compact_vanish (hT : IsCompactOperator T) {e : ι → H} (he : Orthonormal ℂ e) :
    Tendsto (fun i => T (e i)) cofinite (𝓝 0) := by
  obtain ⟨K,hK,hsub⟩ := hT.image_closedBall_subset_compact (1 : ℝ)
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall
    (fun i => hsub ⟨e i, by simp [he.1],rfl⟩)) ?_
  intro y _ hy
  by_contra hn
  have hpos : 0 < ‖⟪y,y⟫‖ ^ 2 := by
    exact sq_pos_of_pos (norm_pos_iff.mpr (mt inner_self_eq_zero.mp hn))
  let f := fun x : H => ‖⟪x,y⟫‖ ^ 2
  have hc : Continuous f := by unfold f; fun_prop
  have hf := hy.frequently (hc.continuousAt.eventually
    (lt_mem_nhds (half_lt_self hpos)))
  have hl := (he.inner_products_summable (T.adjoint y)).tendsto_cofinite_zero
  obtain ⟨i,hi,hj⟩ := (hf.and_eventually (hl.eventually
    (gt_mem_nhds (half_pos hpos)))).exists
  rw [ContinuousLinearMap.adjoint_inner_right] at hj
  exact lt_asymm hi hj

omit [CompleteSpace H] in
theorem infinite_total (hn : ¬ FiniteDimensional ℂ H) (e : ι → H)
    (ht : ∀ x, (∀ i, ⟪e i,x⟫ = 0) → x = 0) : Infinite ι := by
  classical
  by_contra! h
  let S := Submodule.span ℂ (range e)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite _ (finite_range e)
  have he : Sᗮ = ⊥ := by
    refine bot_unique fun x hx => (Submodule.mem_bot _).mpr (ht x fun i => ?_)
    exact S.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self i)) hx
  have hS : S = ⊤ := Submodule.orthogonal_eq_bot_iff.mp he
  exact hn (FiniteDimensional.of_surjective S.subtype fun x =>
    ⟨⟨x, by rw [hS]; trivial⟩,rfl⟩)

/-- Arbitrarily enumerate finite-dimensional eigenspaces. Eigenvectors of
different eigenvalues stay orthogonal, even without sorting the enumeration. -/
theorem compact_basis (hn : ¬ FiniteDimensional ℂ H) (hT : IsCompactOperator T)
    (hs : T.IsSymmetric) (hj : Function.Injective T) :
    ∃ e : ℕ → H, Orthonormal ℂ e ∧ (∀ x, (∀ i, ⟪e i,x⟫ = 0) → x = 0) ∧
      (∀ i, ∃ c : ℂ, T (e i) = c • e i) ∧ Tendsto (fun i => T (e i)) atTop (𝓝 0) := by
  classical
  let E := fun c : ℂ => Module.End.eigenspace T.toLinearMap c
  have hd (c : ℂ) : FiniteDimensional ℂ (E c) := by
    by_cases h : c = 0
    · subst c
      have h0 : E 0 = ⊥ := by
        refine bot_unique fun x hx => (Submodule.mem_bot _).mpr (hj ?_)
        rw [Module.End.mem_eigenspace_iff] at hx
        simpa using hx
      rw [h0]
      infer_instance
    exact ContinuousLinearMap.finite_dimensional_eigenspace hT c h
  let b := fun c => stdOrthonormalBasis ℂ (E c)
  let I := Σ c : ℂ, Fin (finrank ℂ (E c))
  let v := fun i : I => ((b i.1 i.2 : E i.1) : H)
  have hv : Orthonormal ℂ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (v_family := fun c => ⇑(b c)) (fun c => (b c).orthonormal)
  have ht (x : H) (hx : ∀ i, ⟪v i,x⟫ = 0) : x = 0 := by
    rw [← Submodule.mem_bot (R := ℂ), ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hs,
      ← Submodule.iInf_orthogonal,Submodule.mem_iInf]
    intro c
    apply (E c).mem_orthogonal x |>.mpr
    intro y hy
    have he := congrArg (E c).subtype ((b c).sum_repr ⟨y,hy⟩)
    simp only [map_sum,map_smul,Submodule.subtype_apply] at he
    rw [← he,sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_smul_left,show ⟪((b c i : E c) : H),x⟫ = 0 from hx ⟨c,i⟩,mul_zero]
  have hl := compact_vanish hT hv
  have : Infinite I := infinite_total hn v ht
  have : Countable I := by
    apply countable_univ_iff.mp
    apply hl.countable_compl_preimage_ker.mono
    intro i _
    change T (v i) ∉ (𝓝 0).ker
    rw [ker_nhds,mem_singleton_iff]
    exact fun h => hv.ne_zero i (hj (by rw [h,map_zero]))
  obtain ⟨f⟩ : Nonempty (ℕ ≃ I) := nonempty_equiv_of_countable
  refine ⟨v ∘ f, hv.comp f f.injective,?_,?_,?_⟩
  · intro x hx
    exact ht x fun i => by simpa using hx (f.symm i)
  · intro n
    exact ⟨(f n).1,Module.End.mem_eigenspace_iff.mp (b (f n).1 (f n).2).property⟩
  · rw [← Nat.cofinite_eq_atTop]
    exact hl.comp f.injective.tendsto_cofinite

end Weyl.Dirichlet
