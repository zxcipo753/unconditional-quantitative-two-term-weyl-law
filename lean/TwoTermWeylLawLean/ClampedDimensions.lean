module

public import TwoTermWeylLawLean.DirichletMinMax
public import TwoTermWeylLawLean.ClampedFourier

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexConjugate ComplexInnerProductSpace

namespace Weyl.Clamped

open Dirichlet

variable {d m n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f : Func d} {c : Cut} {t : ℝ}

theorem mass_eq {u : Space Ω} (h : ⇑u =ᵐ[dx Ω] f) : ‖u‖ ^ 2 = mass Ω f := by
  rw [← L2_sq]
  exact integral_congr_ae (h.mono fun _ hx => by dsimp only; rw [hx])

theorem energy_one (hΩ : Domain Ω) (hf : ContDiff ℝ ∞ f) :
    energy Ω 1 f = ∑ i, mass Ω (partialAt i f) := by
  have he (x : V d) :
      (∑ I : Fin 1 → Fin d, ‖coordJet f x 1 I‖ ^ 2) =
        ∑ i : Fin d, ‖partialAt i f x‖ ^ 2 := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun I => ?_
    rw [coordJet,iteratedFDeriv_one_apply]
    rfl
  simp_rw [energy,he]
  exact integral_finsetSum _ fun i _ => (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
    (smooth_partial hf i).continuous).norm.integrable_sq

theorem hits_low (hΩ : Domain Ω) (hs : BasisFor Ω (frontier Ω) 0 S)
    (hm : 1 ≤ m) (hf : clamped Ω m f) (hpos : 0 < mass Ω f) (ht : 0 < t)
    (hc : c.test (energy Ω m f) (t ^ (2*m) * mass Ω f)) :
    ∃ i ∈ below S c t, pair Ω f (S.φ i).f ≠ 0 := by
  obtain ⟨u,hu,he,ho,hh⟩ := lift_modes hΩ hs
  have ha := smooth_essential hΩ.2.2.1 hΩ.2.2.2.1 (Impact.wall_null hΩ) hf.1 (wall hf hm)
  let v := liftField hΩ.2.2.1 hΩ.2.2.2.1 ha
  have hv : ⇑(incl Ω v) =ᵐ[dx Ω] f := incl_lift _ _ ha
  have hv' : ‖v‖ ^ 2 = mass Ω f + energy Ω 1 f := by
    change ‖v.val‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option,energy_one hΩ hf.1]
    exact congrArg₂ (· + ·) (mass_eq hv) (Finset.sum_congr rfl fun i _ =>
      mass_eq (ha.1.2.2 i).1.coeFn_toLp)
  rw [pow_mul] at hc
  have hc' := compare hΩ hf hm (sq_pos_of_pos ht) hc
  have hl : c.test (‖v‖ ^ 2) ((t ^ 2 + 1) * ‖incl Ω v‖ ^ 2) := by
    rw [hv',mass_eq hv]
    cases c <;> simp only [Cut.test] at hc' ⊢ <;> linarith
  obtain ⟨i,hi,hn⟩ := low_projection hu ho hh v (by rwa [mass_eq hv]) hl
  rw [inner_pair,pair_congr hv (he i)] at hn
  exact ⟨i,hi,hn⟩

theorem pair_sum {g : Func d} (hg : MemLp g 2 (dx Ω)) (u : Fin n → Func d)
    (hu : ∀ i, MemLp (u i) 2 (dx Ω)) (z : Fin n → ℂ) :
    pair Ω (∑ i, z i • u i) g = ∑ i, z i * pair Ω (u i) g := by
  have hi (i) (_ : i ∈ Finset.univ) :
      Integrable (fun x => z i * (u i x * conj (g x))) (dx Ω) :=
    ((hu i).integrable_mul hg.star).const_mul _
  simp only [pair,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul]

/-- Comparison with the unpowered Dirichlet count, including multiplicities. -/
theorem dimension_le (hΩ : Domain Ω) (hs : BasisFor Ω (frontier Ω) 0 S)
    (hm : 1 ≤ m) (ht : 0 < t)
    (hn : n ∈ dimensions (clamped Ω m) (mass Ω) (energy Ω m) c (t ^ (2*m))) :
    n ≤ (below S c t).ncard := by
  classical
  obtain ⟨u,hu⟩ := hn
  have hi (i : Fin n) : MemLp (u i) 2 (dx Ω) := by
    have h := (hu (Pi.single i 1) (by
      intro he
      simpa using congrFun he i)).1.1
    have he : ∑ j, (Pi.single i (1:ℂ) : Fin n → ℂ) j • u j = u i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    rw [he] at h
    exact bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 h.continuous
  let v := fun i (j : below S c t) => pair Ω (u i) (S.φ j).f
  have hl : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro z hz i
    by_contra hi'
    obtain ⟨hf,hp,hc⟩ := hu z (fun h => hi' (congrFun h i))
    obtain ⟨j,hj,hj'⟩ := hits_low hΩ hs hm hf hp ht hc
    apply hj'
    rw [pair_sum (hs.1 j).1.1.1 u hi]
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v] using
      congrFun hz (⟨j,hj⟩ : below S c t)
  let := (finite_below hs c t).fintype
  simpa only [Module.finrank_pi,Set.fintypeCard_eq_ncard,Fintype.card_fin] using hl.fintype_card_le_finrank

theorem bounded (hΩ : Domain Ω) (hm : 1 ≤ m) (c : Cut) (E : ℝ) :
    BddAbove (dimensions (clamped Ω m) (mass Ω) (energy Ω m) c E) := by
  obtain ⟨S,hs⟩ := Dirichlet.basis hΩ
  let t := max E 1
  have ht : 1 ≤ t := le_max_right _ _
  have he : E ≤ t ^ (2*m) := (le_max_left E 1).trans (le_self_pow₀ ht (by omega))
  refine ⟨(below S c t).ncard, fun n hn =>
    dimension_le hΩ hs hm (zero_lt_one.trans_le ht) ?_⟩
  obtain ⟨u,hu⟩ := hn
  refine ⟨u,fun z hz => ?_⟩
  obtain ⟨hf,hp,hc⟩ := hu z hz
  refine ⟨hf,hp,?_⟩
  have h := mul_le_mul_of_nonneg_right he hp.le
  cases c
  · exact le_trans hc h
  · exact lt_of_lt_of_le hc h

theorem count_le (hΩ : Domain Ω) (hs : BasisFor Ω (frontier Ω) 0 S)
    (hm : 1 ≤ m) (c : Cut) (ht : 0 < t) :
    (sSup (dimensions (clamped Ω m) (mass Ω) (energy Ω m) c (t ^ (2*m))) : ℕ) ≤
      count S.μ c 1 t := by
  have h : sSup (dimensions (clamped Ω m) (mass Ω) (energy Ω m) c (t ^ (2*m))) ≤
      (below S c t).ncard := csSup_le' (fun _ hn => dimension_le hΩ hs hm ht hn)
  simpa [count,below] using (Nat.cast_le (α := ℝ)).mpr h

end Weyl.Clamped
