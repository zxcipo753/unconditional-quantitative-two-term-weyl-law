module

public import TwoTermWeylLawLean.AnalyticLogBound
public import TwoTermWeylLawLean.AnalyticBoundaryCharts
public import TwoTermWeylLawLean.CollarLoss
public import TwoTermWeylLawLean.ChartDensity

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal Classical

namespace Weyl
namespace Analytic

open Tubes Jet

/-! ## Elementary volume & measurability helpers -/

private lemma measurable_indicator_of_continuousOn_open {m : ℕ} {U : Set (V m)} {f : V m → ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U) :
    Measurable (U.indicator f) := by
  refine measurable_of_isOpen fun V hV => ?_
  have hopen : IsOpen (U ∩ f ⁻¹' V) := hf.isOpen_inter_preimage hU hV
  by_cases h0 : (0 : ℝ) ∈ V
  · have heq : U.indicator f ⁻¹' V = (U ∩ f ⁻¹' V) ∪ Uᶜ := by
      ext x; by_cases hx : x ∈ U <;> simp [hx,h0]
    rw [heq]; exact hopen.measurableSet.union hU.measurableSet.compl
  · have heq : U.indicator f ⁻¹' V = U ∩ f ⁻¹' V := by
      ext x; by_cases hx : x ∈ U <;> simp [hx,h0]
    rw [heq]; exact hopen.measurableSet

private lemma initial_of_last_pos {d : ℕ} (hd : 2 ≤ d) {v : V d} (hv : ‖v‖ = 1)
    (hlast : 0 < v ⟨d - 1,by omega⟩) :
    initial (d := d) ((v ⟨d - 1,by omega⟩)⁻¹ • dropLast v) = v := by
  let r : ℝ := v ⟨d - 1,by omega⟩
  let ξ : V (d - 1) := r⁻¹ • dropLast v
  have hnorm_sum : ‖dropLast v‖ ^ 2 + r ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv,one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs] at h1 ⊢
    have hsplit : ∑ i : Fin d, (v i) ^ 2 = (∑ j : Fin (d - 1), (dropLast v j) ^ 2) + r ^ 2 := by
      have hsum := Fin.sum_univ_castSucc (fun i : Fin ((d - 1) + 1) => (v ⟨i.val,by omega⟩) ^ 2)
      have hlhs : ∑ i : Fin d, (v i) ^ 2 = ∑ i : Fin ((d - 1) + 1), (v ⟨i.val,by omega⟩) ^ 2 := by
        refine Finset.sum_bij (fun i _ => (⟨i.val,by omega⟩ : Fin ((d - 1) + 1))) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val,by omega⟩,Finset.mem_univ _,Fin.ext rfl⟩) (fun _ _ => rfl)
      rw [hlhs,hsum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [dropLast,coord,show j.val < d by omega]
    linarith
  have h1ξ : 1 + ‖ξ‖ ^ 2 = (r ^ 2)⁻¹ := by
    dsimp only [ξ]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hlast),mul_pow,inv_pow]
    have hne : r ^ 2 ≠ 0 := pow_ne_zero 2 hlast.ne'
    dsimp only [r] at hnorm_sum hne ⊢
    field_simp [hne]; linarith [hnorm_sum]
  have hsqrt : Real.sqrt (1 + ‖ξ‖ ^ 2) = r⁻¹ := by
    rw [h1ξ,Real.sqrt_inv,Real.sqrt_sq hlast.le]
  change initial (d := d) ξ = v
  ext i
  simp only [initial,hsqrt,inv_inv,graph,PiLp.smul_apply,smul_eq_mul]
  by_cases hi : i.val = d - 1
  · have h1 : i = ⟨d - 1,by omega⟩ := Fin.ext hi
    rw [h1]; simp [r]
  · have hilt : i.val < d - 1 := by omega
    simp only [hi,↓reduceIte,coord,hilt,↓reduceDIte,ξ,PiLp.smul_apply,smul_eq_mul,
      dropLast,show i.val < d by omega]
    rw [← mul_assoc,mul_inv_cancel₀ hlast.ne',one_mul]

private lemma norm_dropLast_le {d : ℕ} (v : V d) : ‖dropLast v‖ ≤ ‖v‖ := by
  have hsq : ‖dropLast v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have hsum := Fin.sum_univ_castSucc (fun i : Fin ((d - 1) + 1) => ‖v ⟨i.val,by omega⟩‖ ^ 2)
      have hlhs : ∑ i : Fin d, ‖v i‖ ^ 2 = ∑ i : Fin ((d - 1) + 1), ‖v ⟨i.val,by omega⟩‖ ^ 2 := by
        refine Finset.sum_bij (fun i _ => (⟨i.val,by omega⟩ : Fin ((d - 1) + 1))) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val,by omega⟩,Finset.mem_univ _,Fin.ext rfl⟩) (fun _ _ => rfl)
      rw [hlhs,hsum]
      have h1 : ∑ j : Fin (d - 1), ‖dropLast v j‖ ^ 2 =
          ∑ j : Fin (d - 1), ‖v ⟨j.val,by omega⟩‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [dropLast,coord,show j.val < d by omega]
      rw [h1]
      simp only [Fin.val_castSucc]
      linarith [sq_nonneg ‖v ⟨(Fin.last (d - 1)).val,by omega⟩‖]
  nlinarith [norm_nonneg (dropLast v),norm_nonneg v]

private lemma dropLast_sub {d : ℕ} (u v : V d) : dropLast (u - v) = dropLast u - dropLast v := by
  ext j
  by_cases hj : j.val < d
  · simp [dropLast,coord,hj]
  · simp [dropLast,coord,hj]

/-! ## Suspension measure bound via Lipschitz pushforward on `Input d` -/

/-- Forward flow suspension of a boundary-chart coordinate set `S ⊆ V (2*(d-1))` over `τ ∈ (0, D)`. -/
def chartSusp {d : ℕ} {Ω : Set (V d)} {cd : ComplexBoundaryData d Ω} {δ_ch C_ch : ℝ}
    {p₀ : V d × V d} (ch : BoundaryChart d Ω cd δ_ch C_ch p₀)
    (D : ℝ) (S : Set (V (2 * (d - 1)))) : Set (State d) :=
  {z : State d | ∃ x ∈ S ∩ ball (0 : V (2 * (d - 1))) δ_ch, ∃ τ ∈ Ioo (0 : ℝ) D,
    z.1 = (ch.Ψ x).1 + τ • (ch.Ψ x).2 ∧ z.2.val = (ch.Ψ x).2}

private lemma volume_input_head_tail {d : ℕ} (hd : 2 ≤ d) {D : ℝ} (_hD : 0 < D)
    (S : Set (V (2 * (d - 1)))) :
    volume {p : Input d | p ⟨0,by omega⟩ ∈ Ioo (0 : ℝ) D ∧
      (WithLp.toLp 2 fun k : Fin (2 * (d - 1)) => p ⟨1 + k.val,by omega⟩) ∈ S} =
      ENNReal.ofReal D * volume S := by
  have hm : d + (d - 1) = (2 * (d - 1)) + 1 := by omega
  let eOf (k : ℕ) : V k ≃ᵐ (Fin k → ℝ) :=
    { toEquiv := WithLp.equiv 2 (Fin k → ℝ)
      measurable_toFun := (PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable
      measurable_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable }
  have heOf_mp (k : ℕ) : MeasurePreserving (eOf k) volume volume := PiLp.volume_preserving_ofLp (Fin k)
  let eSplit : Input d ≃ᵐ ℝ × V (2 * (d - 1)) :=
    (eOf (d + (d - 1))).trans
      (((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hm)).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((2 * (d - 1)) + 1) => ℝ) (0 : Fin ((2 * (d - 1)) + 1)))).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (eOf (2 * (d - 1))).symm))
  have heSplit_mp : MeasurePreserving eSplit volume volume :=
    (heOf_mp _).trans
      (((measurePreserving_piCongrLeft (fun _ => volume) (finCongr hm)).trans
        (volume_preserving_piFinSuccAbove (fun _ : Fin ((2 * (d - 1)) + 1) => ℝ) 0)).trans
        ((MeasurePreserving.id _).prod (heOf_mp (2 * (d - 1))).symm))
  have hfst : ∀ p : Input d, (eSplit p).1 = p ⟨0,by omega⟩ := fun p => rfl
  have hsnd : ∀ p : Input d, (eSplit p).2 =
      WithLp.toLp 2 fun k : Fin (2 * (d - 1)) => p ⟨1 + k.val,by omega⟩ := fun p => by
    ext k
    change p.ofLp ((finCongr hm).symm ((0 : Fin ((2 * (d - 1)) + 1)).succAbove k)) = p ⟨1 + k.val,by omega⟩
    have hidx : (finCongr hm).symm ((0 : Fin ((2 * (d - 1)) + 1)).succAbove k) = ⟨1 + k.val,by omega⟩ := by
      ext; simp; omega
    rw [hidx]
  have hpre : {p : Input d | p ⟨0,by omega⟩ ∈ Ioo (0 : ℝ) D ∧
      (WithLp.toLp 2 fun k : Fin (2 * (d - 1)) => p ⟨1 + k.val,by omega⟩) ∈ S} =
      eSplit ⁻¹' (Ioo (0 : ℝ) D ×ˢ S) := by
    ext p; simp only [Set.mem_preimage,Set.mem_prod,Set.mem_ofPred_eq,hfst,hsnd]
  rw [hpre,heSplit_mp.measure_preimage_equiv,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,sub_zero]

/-- Liouville measure of a boundary-chart suspension is bounded by a uniform constant times `D * volume S`. -/
theorem liouville_chartSusp_le {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {cd : ComplexBoundaryData d Ω} {δ_ch C_ch : ℝ}
    {p₀ : V d × V d} (ch : BoundaryChart d Ω cd δ_ch C_ch p₀)
    {D : ℝ} (hD : 0 < D) (S : Set (V (2 * (d - 1)))) :
    liouville Ω (chartSusp ch D S) ≤
      ENNReal.ofReal ((d : ℝ) * (3 + 2 * D + 12 * (d : ℝ)) ^ (d + (d - 1)) * D) * volume S := by
  have hd : 2 ≤ d := hΩ.1
  let Q : V d ≃ₗᵢ[ℝ] V d := axisPerm ch.hd ch.k_ax ch.neg_ax
  let tail : Input d → V (2 * (d - 1)) := fun p =>
    WithLp.toLp 2 fun k : Fin (2 * (d - 1)) => p ⟨1 + k.val,by omega⟩
  let Φ : Input d → Input d := fun p =>
    let τ : ℝ := p ⟨0,by omega⟩
    let x : V (2 * (d - 1)) := tail p
    let yQ : V d := Q (ch.Ψ x).1 + τ • Q (ch.Ψ x).2
    let vQ : V d := Q (ch.Ψ x).2
    let ξQ : V (d - 1) := (vQ ⟨d - 1,by omega⟩)⁻¹ • dropLast vQ
    WithLp.toLp 2 fun t : Fin (d + (d - 1)) =>
      if h : t.val < d then yQ ⟨t.val,h⟩ else ξQ ⟨t.val - d,by omega⟩
  let A_S : Set (Input d) := {p : Input d | p ⟨0,by omega⟩ ∈ Ioo (0 : ℝ) D ∧ tail p ∈ S ∩ ball 0 δ_ch}
  have hsub : chartSusp ch D S ⊆ isoState Q ⁻¹' (stateChart ch.hd '' (Φ '' A_S)) := by
    rintro z ⟨x,⟨hxS,hxB⟩,τ,hτ,hz1,hz2⟩
    let p : Input d := WithLp.toLp 2 fun t : Fin (d + (d - 1)) =>
      if h : t.val = 0 then τ else x ⟨t.val - 1,by omega⟩
    have hp0 : p ⟨0,by omega⟩ = τ := by simp [p]
    have hptail : tail p = x := by
      ext k; simp only [tail,p,show 1 + k.val ≠ 0 by omega,↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp only; omega))
    have hpA : p ∈ A_S := ⟨by rw [hp0]; exact hτ,by rw [hptail]; exact ⟨hxS,hxB⟩⟩
    refine ⟨Φ p,⟨p,hpA,rfl⟩,?_⟩
    have hvQ1 : ‖Q (ch.Ψ x).2‖ = 1 := by rw [Q.norm_map]; exact (ch.mem_bdry x hxB).2
    have hvQpos : 0 < (Q (ch.Ψ x).2) ⟨d - 1,by omega⟩ :=
      lt_of_lt_of_le (by positivity) (ch.hemisphere x hxB)
    have hpos_eq : position d (Φ p) = Q (ch.Ψ x).1 + τ • Q (ch.Ψ x).2 := by
      ext j; simp [Φ,position,coord,hp0,hptail,show j.val < d + (d - 1) by omega]
    have hsl_eq : Jet.slope d (Φ p) = ((Q (ch.Ψ x).2) ⟨d - 1,by omega⟩)⁻¹ • dropLast (Q (ch.Ψ x).2) := by
      ext j
      have hnot : ¬ (d + j.val < d) := by omega
      simp only [Φ,Jet.slope,coord,show d + j.val < d + (d - 1) by omega,↓reduceDIte,hnot,hp0,hptail]
      exact congrArg (((Q (ch.Ψ x).2) ⟨d - 1,by omega⟩)⁻¹ • dropLast (Q (ch.Ψ x).2)) (Fin.ext (by dsimp only; omega))
    apply Prod.ext
    · change position d (Φ p) = Q z.1
      rw [hpos_eq,hz1,map_add,map_smul]
    · apply Subtype.ext
      change initial (d := d) (Jet.slope d (Φ p)) = Q z.2.val
      rw [hsl_eq,initial_of_last_pos hd hvQ1 hvQpos,hz2]
  -- Lipschitz bound for `Φ` on `A_S`
  let K_Φ : ℝ := 3 + 2 * D + 12 * (d : ℝ)
  have hK_Φ_nn : 0 ≤ K_Φ := by dsimp only [K_Φ]; positivity
  let K_nn : NNReal := ⟨K_Φ,hK_Φ_nn⟩
  have hΦ_lip : LipschitzOnWith K_nn Φ A_S := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p₁ hp₁ p₂ hp₂
    simp only [dist_eq_norm,K_nn]
    change ‖Φ p₁ - Φ p₂‖ ≤ K_Φ * ‖p₁ - p₂‖
    have hτ1 : |p₁ ⟨0,by omega⟩ - p₂ ⟨0,by omega⟩| ≤ ‖p₁ - p₂‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p₁ - p₂) ⟨0,by omega⟩
    have htail_le : ‖tail p₁ - tail p₂‖ ≤ ‖p₁ - p₂‖ := by
      have hsq : ‖tail p₁ - tail p₂‖ ^ 2 ≤ ‖p₁ - p₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
        have hsum : ∑ k : Fin (2 * (d - 1)), ‖(tail p₁ - tail p₂) k‖ ^ 2 ≤
            ∑ t : Fin (d + (d - 1)), ‖(p₁ - p₂) t‖ ^ 2 := by
          let emb : Fin (2 * (d - 1)) ↪ Fin (d + (d - 1)) :=
            ⟨fun k => ⟨1 + k.val,by omega⟩,fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
          have h1 : ∑ k : Fin (2 * (d - 1)), ‖(tail p₁ - tail p₂) k‖ ^ 2 =
              ∑ k : Fin (2 * (d - 1)), ‖(p₁ - p₂) (emb k)‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ => rfl
          rw [h1,← Finset.sum_map Finset.univ emb (fun t => ‖(p₁ - p₂) t‖ ^ 2)]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        exact hsum
      nlinarith [norm_nonneg (tail p₁ - tail p₂),norm_nonneg (p₁ - p₂)]
    have hx1B : tail p₁ ∈ ball (0 : V (2 * (d - 1))) δ_ch := hp₁.2.2
    have hx2B : tail p₂ ∈ ball (0 : V (2 * (d - 1))) δ_ch := hp₂.2.2
    have hΨ12 := ch.lip_hi (tail p₁) hx1B (tail p₂) hx2B
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm] at hΨ12
    have hdy : ‖(ch.Ψ (tail p₁)).1 - (ch.Ψ (tail p₂)).1‖ ≤ 2 * ‖tail p₁ - tail p₂‖ :=
      (le_max_left _ _).trans hΨ12
    have hdu : ‖(ch.Ψ (tail p₁)).2 - (ch.Ψ (tail p₂)).2‖ ≤ 2 * ‖tail p₁ - tail p₂‖ :=
      (le_max_right _ _).trans hΨ12
    let yQ₁ := Q (ch.Ψ (tail p₁)).1 + p₁ ⟨0,by omega⟩ • Q (ch.Ψ (tail p₁)).2
    let yQ₂ := Q (ch.Ψ (tail p₂)).1 + p₂ ⟨0,by omega⟩ • Q (ch.Ψ (tail p₂)).2
    let vQ₁ := Q (ch.Ψ (tail p₁)).2
    let vQ₂ := Q (ch.Ψ (tail p₂)).2
    let r₁ := vQ₁ ⟨d - 1,by omega⟩
    let r₂ := vQ₂ ⟨d - 1,by omega⟩
    let ξQ₁ := r₁⁻¹ • dropLast vQ₁
    let ξQ₂ := r₂⁻¹ • dropLast vQ₂
    have hvQ1_n : ‖vQ₁‖ = 1 := by dsimp only [vQ₁]; rw [Q.norm_map]; exact (ch.mem_bdry _ hx1B).2
    have hvQ2_n : ‖vQ₂‖ = 1 := by dsimp only [vQ₂]; rw [Q.norm_map]; exact (ch.mem_bdry _ hx2B).2
    have hvQ_diff : ‖vQ₁ - vQ₂‖ ≤ 2 * ‖p₁ - p₂‖ := by
      dsimp only [vQ₁,vQ₂]; rw [← map_sub,Q.norm_map]; linarith only [hdu,htail_le]
    have hyQ_diff : ‖yQ₁ - yQ₂‖ ≤ (3 + 2 * D) * ‖p₁ - p₂‖ := by
      have hsp : yQ₁ - yQ₂ = (Q ((ch.Ψ (tail p₁)).1 - (ch.Ψ (tail p₂)).1) +
          (p₁ ⟨0,by omega⟩ - p₂ ⟨0,by omega⟩) • vQ₁) + p₂ ⟨0,by omega⟩ • (vQ₁ - vQ₂) := by
        dsimp only [yQ₁,yQ₂,vQ₁,vQ₂]; rw [map_sub]; module
      rw [hsp]
      have htri := (norm_add_le (Q ((ch.Ψ (tail p₁)).1 - (ch.Ψ (tail p₂)).1) +
          (p₁ ⟨0,by omega⟩ - p₂ ⟨0,by omega⟩) • vQ₁) (p₂ ⟨0,by omega⟩ • (vQ₁ - vQ₂))).trans
        (add_le_add (norm_add_le _ _) le_rfl)
      rw [Q.norm_map,norm_smul,Real.norm_eq_abs,hvQ1_n,mul_one,norm_smul,Real.norm_eq_abs,
        abs_of_pos hp₂.1.1] at htri
      have hD_le : p₂ ⟨0,by omega⟩ * ‖vQ₁ - vQ₂‖ ≤ D * (2 * ‖p₁ - p₂‖) :=
        mul_le_mul hp₂.1.2.le hvQ_diff (norm_nonneg _) hD.le
      linarith only [htri,hdy,htail_le,hτ1,hD_le]
    have hξQ_diff : ‖ξQ₁ - ξQ₂‖ ≤ 12 * (d : ℝ) * ‖p₁ - p₂‖ := by
      have hr1 : (2 * Real.sqrt d)⁻¹ ≤ r₁ := ch.hemisphere _ hx1B
      have hr2 : (2 * Real.sqrt d)⁻¹ ≤ r₂ := ch.hemisphere _ hx2B
      have hsqd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
      have hsqd_ge1 : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
      have hr1_pos : 0 < r₁ := lt_of_lt_of_le (by positivity) hr1
      have hr2_pos : 0 < r₂ := lt_of_lt_of_le (by positivity) hr2
      have hr1_inv : r₁⁻¹ ≤ 2 * Real.sqrt d := by
        have := inv_anti₀ (by positivity : 0 < (2 * Real.sqrt d)⁻¹) hr1
        rwa [inv_inv] at this
      have hr2_inv : r₂⁻¹ ≤ 2 * Real.sqrt d := by
        have := inv_anti₀ (by positivity : 0 < (2 * Real.sqrt d)⁻¹) hr2
        rwa [inv_inv] at this
      have hr_diff : |r₁⁻¹ - r₂⁻¹| ≤ 4 * (d : ℝ) * ‖vQ₁ - vQ₂‖ := by
        have heq : r₁⁻¹ - r₂⁻¹ = (r₂ - r₁) * (r₁⁻¹ * r₂⁻¹) := by field_simp [hr1_pos.ne',hr2_pos.ne']
        rw [heq,abs_mul,abs_of_pos (mul_pos (inv_pos.mpr hr1_pos) (inv_pos.mpr hr2_pos))]
        have h1 : |r₂ - r₁| ≤ ‖vQ₁ - vQ₂‖ := by
          rw [abs_sub_comm]
          simpa [Real.norm_eq_abs,r₁,r₂] using PiLp.norm_apply_le (vQ₁ - vQ₂) ⟨d - 1,by omega⟩
        have h2 : r₁⁻¹ * r₂⁻¹ ≤ 4 * (d : ℝ) := by
          have hmul := mul_le_mul hr1_inv hr2_inv (inv_pos.mpr hr2_pos).le (by positivity)
          have hsq : (2 * Real.sqrt d) * (2 * Real.sqrt d) = 4 * (d : ℝ) := by
            have := Real.mul_self_sqrt (Nat.cast_nonneg d); linarith
          linarith only [hmul,hsq]
        calc |r₂ - r₁| * (r₁⁻¹ * r₂⁻¹) ≤ ‖vQ₁ - vQ₂‖ * (4 * (d : ℝ)) :=
              mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
          _ = 4 * (d : ℝ) * ‖vQ₁ - vQ₂‖ := by ring
      have hsp : ξQ₁ - ξQ₂ = r₁⁻¹ • dropLast (vQ₁ - vQ₂) + (r₁⁻¹ - r₂⁻¹) • dropLast vQ₂ := by
        dsimp only [ξQ₁,ξQ₂]; rw [dropLast_sub]; module
      rw [hsp]
      have htri := norm_add_le (r₁⁻¹ • dropLast (vQ₁ - vQ₂)) ((r₁⁻¹ - r₂⁻¹) • dropLast vQ₂)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr1_pos),norm_smul,Real.norm_eq_abs] at htri
      have ht1 : r₁⁻¹ * ‖dropLast (vQ₁ - vQ₂)‖ ≤ 4 * (d : ℝ) * ‖p₁ - p₂‖ := by
        have h1 : ‖dropLast (vQ₁ - vQ₂)‖ ≤ 2 * ‖p₁ - p₂‖ := (norm_dropLast_le _).trans hvQ_diff
        have h2 : Real.sqrt d ≤ (d : ℝ) := by
          have : (Real.sqrt d) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
          nlinarith only [this,hsqd_ge1]
        calc r₁⁻¹ * ‖dropLast (vQ₁ - vQ₂)‖ ≤ (2 * Real.sqrt d) * (2 * ‖p₁ - p₂‖) :=
              mul_le_mul hr1_inv h1 (norm_nonneg _) (by positivity)
          _ ≤ (2 * (d : ℝ)) * (2 * ‖p₁ - p₂‖) := by gcongr
          _ = 4 * (d : ℝ) * ‖p₁ - p₂‖ := by ring
      have ht2 : |r₁⁻¹ - r₂⁻¹| * ‖dropLast vQ₂‖ ≤ 8 * (d : ℝ) * ‖p₁ - p₂‖ := by
        have h1 : ‖dropLast vQ₂‖ ≤ 1 := (norm_dropLast_le _).trans hvQ2_n.le
        calc |r₁⁻¹ - r₂⁻¹| * ‖dropLast vQ₂‖ ≤ |r₁⁻¹ - r₂⁻¹| * 1 :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ ≤ 4 * (d : ℝ) * (2 * ‖p₁ - p₂‖) := by
              rw [mul_one]; exact hr_diff.trans (mul_le_mul_of_nonneg_left hvQ_diff (by positivity))
          _ = 8 * (d : ℝ) * ‖p₁ - p₂‖ := by ring
      linarith only [htri,ht1,ht2]
    have hnorm_split : ‖Φ p₁ - Φ p₂‖ ≤ ‖yQ₁ - yQ₂‖ + ‖ξQ₁ - ξQ₂‖ := by
      have hsq : ‖Φ p₁ - Φ p₂‖ ^ 2 = ‖yQ₁ - yQ₂‖ ^ 2 + ‖ξQ₁ - ξQ₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp [Φ,yQ₁,yQ₂,j.isLt]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hnot : ¬ (d + j.val < d) := by omega
          simp only [Φ,ξQ₁,ξQ₂,vQ₁,vQ₂,r₁,r₂,PiLp.sub_apply,Fin.val_natAdd,hnot,↓reduceDIte,Nat.add_sub_cancel_left,
            Fin.eta]
      nlinarith [norm_nonneg (Φ p₁ - Φ p₂),norm_nonneg (yQ₁ - yQ₂),norm_nonneg (ξQ₁ - ξQ₂)]
    dsimp only [K_Φ]; linarith only [hnorm_split,hyQ_diff,hξQ_diff]
  -- Chain `isoState_preserving` + `liouville_stateChart_le` + `volume_image_le_of_lipschitzOnWith`
  have hmp := isoState_preserving Q Ω
  let T := stateChart ch.hd '' (Φ '' A_S)
  have hpre : liouville Ω (isoState Q ⁻¹' T) ≤ liouville (Q '' Ω) T := by
    have hsub' : isoState Q ⁻¹' T ⊆ isoState Q ⁻¹' toMeasurable (liouville (Q '' Ω)) T :=
      preimage_mono (subset_toMeasurable _ _)
    refine (measure_mono hsub').trans ?_
    rw [hmp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,measure_toMeasurable]
  have hvolA : volume A_S ≤ ENNReal.ofReal D * volume S := by
    have hsubA : A_S ⊆ {p : Input d | p ⟨0,by omega⟩ ∈ Ioo (0 : ℝ) D ∧ tail p ∈ S} :=
      fun p hp => ⟨hp.1,hp.2.1⟩
    exact (measure_mono hsubA).trans_eq (volume_input_head_tail hd hD S)
  calc liouville Ω (chartSusp ch D S)
      ≤ liouville Ω (isoState Q ⁻¹' T) := measure_mono hsub
    _ ≤ liouville (Q '' Ω) T := hpre
    _ ≤ (d : ℝ≥0∞) * volume (Φ '' A_S) := liouville_stateChart_le ch.hd (Q '' Ω) (Φ '' A_S)
    _ ≤ (d : ℝ≥0∞) * (((K_nn : ℝ≥0∞) ^ (d + (d - 1))) * volume A_S) :=
        mul_le_mul_right (volume_image_le_of_lipschitzOnWith hΦ_lip) _
    _ ≤ (d : ℝ≥0∞) * (((K_nn : ℝ≥0∞) ^ (d + (d - 1))) * (ENNReal.ofReal D * volume S)) :=
        mul_le_mul_right (mul_le_mul_right hvolA _) _
    _ = ENNReal.ofReal ((d : ℝ) * K_Φ ^ (d + (d - 1)) * D) * volume S := by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast,ENNReal.ofReal_pow hK_Φ_nn]
        have hcoe : (K_nn : ℝ≥0∞) = ENNReal.ofReal K_Φ := (ENNReal.ofReal_eq_coe_nnreal hK_Φ_nn).symm
        rw [hcoe]; ac_rfl

/-! ## Backward projection on convex domains -/

/-- Along any regular orbit in a convex domain, the hit sequence matches `billiardIter`. -/
private lemma orbit_eq_billiardIter {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) {z : State d} {o : Orbit d} (ho : Regular Ω z o) (j : ℕ) :
    (o.y j, o.u j) = billiardIter Ω j (o.y 0, o.u 0) := by
  have hw0 : Inward Ω (o.y 0, o.u 0) := by
    refine ⟨ho.hit 0,ho.speed 0,?_⟩
    have hstep := ho.step (-1)
    simp only [neg_add_cancel] at hstep
    have hout : 0 < ⟪o.u (-1), normal Ω (o.y 0)⟫ := by
      simpa using (ho.2.2.2.2.2.2.2.2 0).2.2.1
    rw [hstep,reflect,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      normal_norm hΩ (ho.hit 0),one_pow,mul_one]
    linarith
  induction j with
  | zero => simp [billiardIter]
  | succ j ih =>
    have hnext : billiardIter Ω (j + 1) (o.y 0, o.u 0) = billiardNext Ω (billiardIter Ω j (o.y 0, o.u 0)) := by
      simp [billiardIter,Function.iterate_succ_apply']
    rw [hnext,← ih]
    have hwj : Inward Ω (o.y j, o.u j) := by rw [ih]; exact inward_billiardIter hΩ hconv hw0 j
    have hdt : 0 < o.t ((j : ℤ) + 1) - o.t (j : ℤ) := sub_pos.mpr (ho.mono (by omega))
    have hend : o.y j + (o.t ((j : ℤ) + 1) - o.t (j : ℤ)) • o.u j = o.y ((j : ℤ) + 1) := ho.endpt (j : ℤ)
    have hlen : chordLen Ω (o.y j) (o.u j) = o.t ((j : ℤ) + 1) - o.t (j : ℤ) := by
      exact chordLen_eq_of_hit hΩ hconv hwj.1 hwj.2.1 hwj.2.2 hdt (by rw [hend]; exact ho.hit ((j : ℤ) + 1))
    apply Prod.ext
    · dsimp only [billiardNext]; rw [hlen,hend]; simp
    · dsimp only [billiardNext]; rw [hlen,hend]; simp [ho.step (j : ℤ)]

/-- Pure convexity backward projection: any `z ∈ nearSection Ω L ε q \ Collar.visits Ω (-D) L L⁻¹`
lies on the forward suspension of a boundary state `w₀ ∈ Cap Ω L⁻¹` with small `q`-th displacement. -/
private lemma backward_projection_small_displacement {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) {D : ℝ} (hD_pos : 0 < D)
    (hD_lt : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ < D)
    {L q : ℕ} (hL1 : 1 ≤ L) (hq1 : 1 ≤ q) (_hqL : q ≤ L)
    {ε : ℝ} (hε : ε ≤ (2 * (L : ℝ))⁻¹)
    {z : State d} (hz : z ∈ nearSection Ω L ε q \ Collar.visits Ω (-D) (L : ℝ) (L : ℝ)⁻¹) :
    ∃ w₀ ∈ Cap Ω (L : ℝ)⁻¹, ∃ τ₀ ∈ Ioo (0 : ℝ) D,
      z.1 = w₀.1 + τ₀ • w₀.2 ∧ z.2.val = w₀.2 ∧
      ‖(billiardIter Ω q w₀).1 - w₀.1‖ ≤ 3 * (1 + D) * (L : ℝ) * ε := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  obtain ⟨⟨o,ho,s,hs_pos,hs_leL,⟨hs_lo,hs_hi⟩,hgap⟩,hnotv⟩ := hz
  let w₀ : V d × V d := (o.y 0, o.u 0)
  let τ₀ : ℝ := -o.t 0
  have hτ₀_pos : 0 < τ₀ := by dsimp only [τ₀]; linarith [ho.2.1]
  have hz1_eq : z.1 = w₀.1 + τ₀ • w₀.2 := by
    have h0 := ho.2.2.2.1
    unfold Orbit.atFlight at h0
    dsimp only [w₀,τ₀]; rw [zero_sub] at h0; simpa using h0.symm
  have hz2_eq : z.2.val = w₀.2 := ho.2.2.2.2.1.symm
  have hτ₀_ltD : τ₀ < D := by
    have hnorm : ‖z.1 - w₀.1‖ = τ₀ := by
      rw [hz1_eq,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hτ₀_pos,ho.speed 0,mul_one]
    rw [← hnorm]; exact hD_lt z.1 (subset_closure ho.1) w₀.1 (ho.hit 0).1
  have hinc_of_not_visit : ∀ i : ℤ, o.t i ∈ Icc (-D) (L : ℝ) → (L : ℝ)⁻¹ < inc Ω (o.y i, o.u i) := by
    intro i hti
    have hti_fl : o.t i ∈ Icc (o.t i) (o.t (i + 1)) := ⟨le_rfl,(ho.mono (by omega)).le⟩
    have hpos_i : (Impact.flow Ω (o.t i) z).1 = o.y i := by
      rw [Collar.flight_position hΩ.2.2.1 ho hti_fl,Orbit.atFlight,sub_self,zero_smul,add_zero]
    have hinc_i : Collar.incidence Ω (Impact.flow Ω (o.t i) z) = inc Ω (o.y i, o.u i) := by
      rw [Collar.flight_incidence hΩ.2.2.1 ho hti_fl,Orbit.atFlight,sub_self,zero_smul,add_zero]
      have hout : 0 < ⟪o.u (i - 1), normal Ω (o.y i)⟫ := (ho.2.2.2.2.2.2.2.2 i).2.2.1
      have hst : o.u i = reflect (normal Ω (o.y i)) (o.u (i - 1)) := (ho.2.2.2.2.2.2.2.2 i).2.2.2.1
      have hinw : ⟪o.u i, normal Ω (o.y i)⟫ < 0 := by
        rw [hst,reflect,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
          normal_norm hΩ (ho.hit i),one_pow,mul_one]; linarith
      unfold inc
      rw [real_inner_comm,abs_of_neg hinw]
    by_contra hle
    push Not at hle
    apply hnotv
    refine ⟨⟨o,ho⟩,o.t i,hti,?_⟩
    refine ⟨?_,by rw [hinc_i]; exact hle⟩
    rw [hpos_i,sd_boundary (ho.hit i)]
    positivity
  have hinc0 : (L : ℝ)⁻¹ < inc Ω w₀ :=
    hinc_of_not_visit 0 ⟨by dsimp only [τ₀] at hτ₀_ltD; linarith,by linarith [ho.2.1,hL_pos]⟩
  have hincq : (L : ℝ)⁻¹ < inc Ω (o.y q, o.u q) := by
    have h1 : 0 < o.t (q : ℤ) := lt_of_lt_of_le ho.2.2.1 (ho.mono.monotone (by omega : (1 : ℤ) ≤ q))
    exact hinc_of_not_visit (q : ℤ) ⟨by linarith,hs_lo.trans hs_leL⟩
  have hw₀_cap : w₀ ∈ Cap Ω (L : ℝ)⁻¹ := ⟨ho.hit 0,ho.speed 0,hinc0.le⟩
  refine ⟨w₀,hw₀_cap,τ₀,⟨hτ₀_pos,hτ₀_ltD⟩,hz1_eq,hz2_eq,?_⟩
  have hiter_q : (billiardIter Ω q w₀).1 = o.y q := by
    have h := congrArg Prod.fst (orbit_eq_billiardIter hΩ hconv ho q)
    exact h.symm
  rw [hiter_q]
  -- Convex support-hyperplane estimate on `|τ_q - τ₀|`
  let x' : V d := o.atFlight q s
  let u' : V d := o.u q
  let τ_q : ℝ := s - o.t (q : ℤ)
  let p : V d := x' - τ₀ • u'
  have hgap_x : ‖x' - z.1‖ ≤ ε := by
    unfold gap at hgap; linarith [norm_nonneg (u' - z.2.val)]
  have hgap_u : ‖u' - z.2.val‖ ≤ ε := by
    unfold gap at hgap; linarith [norm_nonneg (x' - z.1)]
  have hp_w0 : ‖p - w₀.1‖ ≤ (1 + D) * ε := by
    have heq : p - w₀.1 = (x' - z.1) - τ₀ • (u' - z.2.val) := by
      dsimp only [p]; rw [hz1_eq,hz2_eq]; module
    rw [heq]
    have h1 := norm_sub_le (x' - z.1) (τ₀ • (u' - z.2.val))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hτ₀_pos] at h1
    have h2 : τ₀ * ‖u' - z.2.val‖ ≤ D * ε :=
      mul_le_mul hτ₀_ltD.le hgap_u (norm_nonneg _) hD_pos.le
    linarith only [h1,hgap_x,h2]
  have hyq_eq : o.y q = x' - τ_q • u' := by
    dsimp only [x',u',τ_q,Orbit.atFlight]; module
  have hyq_sub_p : o.y q - p = (τ₀ - τ_q) • u' := by
    rw [hyq_eq]; dsimp only [p]; module
  have hdiff_τ : |τ₀ - τ_q| ≤ 2 * (1 + D) * (L : ℝ) * ε := by
    rw [abs_le]
    constructor
    · -- Lower bound: `τ_q - τ₀ ≤ 2 * (1 + D) * L * ε`
      by_cases hle : τ_q ≤ τ₀
      · have hε_nn : 0 ≤ ε := (norm_nonneg _).trans hgap_x
        have hnn : 0 ≤ 2 * (1 + D) * (L : ℝ) * ε := by positivity
        linarith only [hle,hnn]
      · have hgt : 0 ≤ τ_q - τ₀ := by linarith
        have hsup : ⟪o.y q - w₀.1, normal Ω w₀.1⟫ ≤ 0 :=
          convex_support_le hΩ hconv (ho.hit 0) (ho.hit q).1
        have hdecomp : o.y q - w₀.1 = (τ_q - τ₀) • (-u') + (p - w₀.1) := by
          have : o.y q - w₀.1 = (o.y q - p) + (p - w₀.1) := by abel
          rw [this,hyq_sub_p]; module
        rw [hdecomp,inner_add_left,real_inner_smul_left] at hsup
        have hu_dot : (2 * (L : ℝ))⁻¹ ≤ ⟪-u', normal Ω w₀.1⟫ := by
          have hsp : ⟪-u', normal Ω w₀.1⟫ = inc Ω w₀ - ⟪u' - z.2.val, normal Ω w₀.1⟫ := by
            unfold inc; rw [inner_neg_left,inner_sub_left,hz2_eq]; ring
          have hcs := abs_real_inner_le_norm (u' - z.2.val) (normal Ω w₀.1)
          rw [normal_norm hΩ (ho.hit 0),mul_one] at hcs
          have hle_ε := (abs_le.mp (hcs.trans hgap_u)).2
          have hhalf : (2 * (L : ℝ))⁻¹ = (L : ℝ)⁻¹ / 2 := by rw [mul_inv,div_eq_mul_inv,mul_comm]
          linarith only [hsp,hle_ε,hinc0,hε,hhalf]
        have hp_dot : -(‖p - w₀.1‖) ≤ ⟪p - w₀.1, normal Ω w₀.1⟫ := by
          have hcs := abs_real_inner_le_norm (p - w₀.1) (normal Ω w₀.1)
          rw [normal_norm hΩ (ho.hit 0),mul_one] at hcs
          exact (abs_le.mp hcs).1
        have hmul : (τ_q - τ₀) * (2 * (L : ℝ))⁻¹ ≤ (1 + D) * ε := by
          have h1 := mul_le_mul_of_nonneg_left hu_dot hgt
          linarith only [h1,hsup,hp_dot,hp_w0]
        have hres : τ_q - τ₀ ≤ 2 * (1 + D) * (L : ℝ) * ε := by
          have h2L : (0 : ℝ) < 2 * (L : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_right hmul h2L.le
          rw [mul_assoc,inv_mul_cancel₀ h2L.ne',mul_one] at this
          linarith only [this]
        linarith only [hres]
    · -- Upper bound: `τ₀ - τ_q ≤ (1 + D) * L * ε ≤ 2 * (1 + D) * L * ε`
      by_cases hle : τ₀ ≤ τ_q
      · have hε_nn : 0 ≤ ε := (norm_nonneg _).trans hgap_x
        have hnn : 0 ≤ 2 * (1 + D) * (L : ℝ) * ε := by positivity
        linarith only [hle,hnn]
      · have hgt : 0 ≤ τ₀ - τ_q := by linarith
        have hsup : ⟪w₀.1 - o.y q, normal Ω (o.y q)⟫ ≤ 0 :=
          convex_support_le hΩ hconv (ho.hit q) (ho.hit 0).1
        have hp_sub_yq : p - o.y q = (τ₀ - τ_q) • (-u') := by rw [← neg_sub,hyq_sub_p]; module
        have hdot : (τ₀ - τ_q) * inc Ω (o.y q, o.u q) = ⟪p - o.y q, normal Ω (o.y q)⟫ := by
          rw [hp_sub_yq,real_inner_smul_left,inner_neg_left]; rfl
        have hsplit : ⟪p - o.y q, normal Ω (o.y q)⟫ =
            ⟪p - w₀.1, normal Ω (o.y q)⟫ + ⟪w₀.1 - o.y q, normal Ω (o.y q)⟫ := by
          rw [← inner_add_left,sub_add_sub_cancel]
        have hp_dot : ⟪p - w₀.1, normal Ω (o.y q)⟫ ≤ ‖p - w₀.1‖ := by
          have hcs := real_inner_le_norm (p - w₀.1) (normal Ω (o.y q))
          rwa [normal_norm hΩ (ho.hit q),mul_one] at hcs
        have hmul : (τ₀ - τ_q) * (L : ℝ)⁻¹ ≤ (1 + D) * ε := by
          have h1 := mul_le_mul_of_nonneg_left hincq.le hgt
          linarith only [h1,hdot,hsplit,hp_dot,hsup,hp_w0]
        have hres : τ₀ - τ_q ≤ (1 + D) * (L : ℝ) * ε := by
          have := mul_le_mul_of_nonneg_right hmul hL_pos.le
          rw [mul_assoc,inv_mul_cancel₀ hL_pos.ne',mul_one] at this
          linarith only [this]
        have hε_nn : 0 ≤ ε := (norm_nonneg _).trans hgap_x
        have hnn : 0 ≤ (1 + D) * (L : ℝ) * ε := by positivity
        linarith only [hres,hnn]
  have hsp : o.y q - w₀.1 = (τ₀ - τ_q) • u' + (p - w₀.1) := by
    rw [← hyq_sub_p]; abel
  rw [hsp]
  have htri := norm_add_le ((τ₀ - τ_q) • u') (p - w₀.1)
  rw [norm_smul,Real.norm_eq_abs,ho.speed q,mul_one] at htri
  have hε_nn : 0 ≤ ε := (norm_nonneg _).trans hgap_x
  have h1D : (1 + D) * ε ≤ (1 + D) * (L : ℝ) * ε := by
    have := mul_le_mul_of_nonneg_left hL_ge1 (by positivity : 0 ≤ (1 + D) * ε)
    linarith only [this]
  linarith only [htri,hdiff_τ,hp_w0,h1D]

/-! ## Finite boundary atlas, maximal separated net, and connectedness reachability -/

/-- Cover `frontier Ω × S^{d-1}` by finitely many uniform analytic boundary charts. -/
private lemma exists_finite_boundary_atlas {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (cd : ComplexBoundaryData d Ω) {δ_ch C_ch : ℝ} (hδ_ch : 0 < δ_ch)
    (hch : ∀ p₀ : V d × V d, p₀.1 ∈ frontier Ω → ‖p₀.2‖ = 1 →
      Nonempty (BoundaryChart d Ω cd δ_ch C_ch p₀)) :
    ∃ (M_at : ℕ) (p_a : Fin M_at → V d × V d)
      (_ : ∀ a : Fin M_at, BoundaryChart d Ω cd δ_ch C_ch (p_a a)),
      ∀ w : V d × V d, w.1 ∈ frontier Ω → ‖w.2‖ = 1 →
        ∃ a : Fin M_at, dist w (p_a a) < δ_ch / 64 := by
  obtain ⟨R,hR⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
  have hfr_comp : IsCompact (frontier Ω) :=
    (isCompact_closedBall (0 : V d) R).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal hR isClosed_closedBall))
  let S : Set (V d × V d) := frontier Ω ×ˢ sphere (0 : V d) 1
  have hS_comp : IsCompact S := hfr_comp.prod (isCompact_sphere 0 1)
  obtain ⟨F,hFcov⟩ := hS_comp.elim_finite_subcover
    (fun p : S => ball p.1 (δ_ch / 64)) (fun _ => isOpen_ball)
    (fun w hw => mem_iUnion.mpr ⟨⟨w,hw⟩,mem_ball_self (by positivity)⟩)
  let e : Fin F.card ≃ F := F.equivFin.symm
  let p_a : Fin F.card → V d × V d := fun a => (e a).1.1
  have hp_mem : ∀ a : Fin F.card, p_a a ∈ S := fun a => (e a).1.2
  let ch : ∀ a : Fin F.card, BoundaryChart d Ω cd δ_ch C_ch (p_a a) := fun a =>
    Classical.choice (hch (p_a a) (hp_mem a).1 (mem_sphere_zero_iff_norm.mp (hp_mem a).2))
  refine ⟨F.card,p_a,ch,fun w hw1 hw2 => ?_⟩
  have hmem : w ∈ ⋃ p ∈ F, ball p.1 (δ_ch / 64) := hFcov ⟨hw1,mem_sphere_zero_iff_norm.mpr hw2⟩
  obtain ⟨p,hpF,hwp⟩ := mem_iUnion₂.mp hmem
  refine ⟨e.symm ⟨p,hpF⟩,?_⟩
  have heq : p_a (e.symm ⟨p,hpF⟩) = p.1 := by dsimp only [p_a]; rw [Equiv.apply_symm_apply]
  rw [heq]; exact mem_ball.mp hwp

/-- Volume packing bound on any `r_sep`-separated finite subset of `Cap Ω b`. -/
private lemma separated_card_le {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {R_tot : ℝ} (hR : 1 ≤ R_tot) (hΩR : Ω ⊆ closedBall (0 : V d) R_tot)
    {b r_sep : ℝ} (hr_pos : 0 < r_sep) (hr_le1 : r_sep ≤ 1)
    {S : Finset (V d × V d)} (hS_cap : ∀ w ∈ S, w ∈ Cap Ω b)
    (hS_sep : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → r_sep ≤ dist w₁ w₂) :
    (S.card : ℝ) ≤ ((R_tot + 1) / (r_sep / 2)) ^ (2 * d) := by
  have hd : 2 ≤ d := hΩ.1
  have hclR : closure Ω ⊆ closedBall (0 : V d) R_tot := closure_minimal hΩR isClosed_closedBall
  let μ : Measure (V d × V d) := volume.prod volume
  have hdisj : PairwiseDisjoint (S : Set (V d × V d)) fun w => ball w (r_sep / 2) := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [Function.onFun,Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : dist w₁ w₂ < r_sep := by
      calc dist w₁ w₂ ≤ dist w₁ x + dist x w₂ := dist_triangle _ _ _
        _ < r_sep / 2 + r_sep / 2 := add_lt_add (by rw [dist_comm]; exact mem_ball.mp hx₁) (mem_ball.mp hx₂)
        _ = r_sep := by ring
    exact h1.not_ge (hS_sep w₁ hw₁ w₂ hw₂ hne)
  have hsub : (⋃ w ∈ S, ball w (r_sep / 2)) ⊆ ball (0 : V d × V d) (R_tot + 1) := by
    intro x hx
    obtain ⟨w,hwS,hxw⟩ := mem_iUnion₂.mp hx
    have hwC := hS_cap w hwS
    have hw1 : ‖w.1‖ ≤ R_tot := by simpa [mem_closedBall_zero_iff] using hclR hwC.1.1
    have hw2 : ‖w.2‖ ≤ R_tot := hwC.2.1.le.trans hR
    have hdist0 : dist w (0 : V d × V d) ≤ R_tot := by
      rw [Prod.dist_eq,show (0 : V d × V d) = (0,0) from rfl,dist_zero_right,dist_zero_right]; exact max_le hw1 hw2
    rw [mem_ball]
    calc dist x 0 ≤ dist x w + dist w 0 := dist_triangle _ _ _
      _ < r_sep / 2 + R_tot := add_lt_add_of_lt_of_le (mem_ball.mp hxw) hdist0
      _ ≤ R_tot + 1 := by linarith only [hr_le1]
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have : Nontrivial (V d) := inferInstance
  have hball_vol : ∀ (p : V d × V d) {r : ℝ}, 0 < r →
      μ (ball p r) = ENNReal.ofReal (r ^ (2 * d)) * (volume (ball (0 : V d) 1)) ^ 2 := by
    intro p r hr
    have hprod : ball p r = ball p.1 r ×ˢ ball p.2 r := by
      ext q; simp [mem_ball,Prod.dist_eq,max_lt_iff]
    rw [hprod,Measure.prod_prod]
    have hdim : Module.finrank ℝ (V d) = d := finrank_euclideanSpace_fin
    rw [Measure.addHaar_ball volume p.1 hr.le,Measure.addHaar_ball volume p.2 hr.le,hdim,
      mul_comm 2 d,pow_mul,sq,ENNReal.ofReal_mul (by positivity),sq]
    ac_rfl
  have hmeas_sum : (S.card : ℝ≥0∞) * μ (ball (0 : V d × V d) (r_sep / 2)) ≤
      μ (ball (0 : V d × V d) (R_tot + 1)) := by
    calc (S.card : ℝ≥0∞) * μ (ball (0 : V d × V d) (r_sep / 2))
        = ∑ _w ∈ S, μ (ball (0 : V d × V d) (r_sep / 2)) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ = ∑ w ∈ S, μ (ball w (r_sep / 2)) := Finset.sum_congr rfl fun w _ => by
            rw [hball_vol w (by positivity),hball_vol 0 (by positivity)]
      _ = μ (⋃ w ∈ S, ball w (r_sep / 2)) :=
            (measure_biUnion_finset hdisj fun _ _ => measurableSet_ball).symm
      _ ≤ μ (ball (0 : V d × V d) (R_tot + 1)) := measure_mono hsub
  rw [hball_vol 0 (by positivity : 0 < r_sep / 2),hball_vol 0 (by positivity : 0 < R_tot + 1)] at hmeas_sum
  have hV1_pos : (0 : ℝ≥0∞) < volume (ball (0 : V d) 1) :=
    isOpen_ball.measure_pos volume (nonempty_ball.mpr one_pos)
  have hV1_ne_top : volume (ball (0 : V d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hV2_ne0 : (volume (ball (0 : V d) 1)) ^ 2 ≠ 0 := pow_ne_zero 2 hV1_pos.ne'
  have hV2_ne_top : (volume (ball (0 : V d) 1)) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hV1_ne_top
  rw [← mul_assoc] at hmeas_sum
  have hcancel := (ENNReal.mul_le_mul_iff_left hV2_ne0 hV2_ne_top).mp hmeas_sum
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcancel
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact hreal

/-- Existence of a maximal `r_sep`-separated finite net in `Cap Ω b` containing `w_*`. -/
private lemma exists_maximal_net {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {R_tot : ℝ} (hR : 1 ≤ R_tot) (hΩR : Ω ⊆ closedBall (0 : V d) R_tot)
    {b r_sep : ℝ} (hr_pos : 0 < r_sep) (hr_le1 : r_sep ≤ 1)
    {w_star : V d × V d} (hw_star : w_star ∈ Cap Ω b) :
    ∃ S : Finset (V d × V d),
      w_star ∈ S ∧
      (∀ w ∈ S, w ∈ Cap Ω b) ∧
      (∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → r_sep ≤ dist w₁ w₂) ∧
      (∀ w ∈ Cap Ω b, ∃ s ∈ S, dist w s < r_sep) ∧
      (S.card : ℝ) ≤ ((R_tot + 1) / (r_sep / 2)) ^ (2 * d) := by
  let N_max : ℕ := Nat.floor (((R_tot + 1) / (r_sep / 2)) ^ (2 * d)) + 1
  have hbound : ∀ S : Finset (V d × V d), (∀ w ∈ S, w ∈ Cap Ω b) →
      (∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → r_sep ≤ dist w₁ w₂) → S.card < N_max := fun S hC hSep => by
    have h1 := separated_card_le hΩ hR hΩR hr_pos hr_le1 hC hSep
    have h2 : S.card ≤ Nat.floor (((R_tot + 1) / (r_sep / 2)) ^ (2 * d)) := Nat.le_floor h1
    dsimp only [N_max]; omega
  -- Strong induction on `k = N_max - S.card`
  have hgrow : ∀ k : ℕ, ∀ S : Finset (V d × V d),
      N_max - S.card ≤ k → w_star ∈ S → (∀ w ∈ S, w ∈ Cap Ω b) →
      (∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → r_sep ≤ dist w₁ w₂) →
      ∃ T : Finset (V d × V d), w_star ∈ T ∧ (∀ w ∈ T, w ∈ Cap Ω b) ∧
        (∀ w₁ ∈ T, ∀ w₂ ∈ T, w₁ ≠ w₂ → r_sep ≤ dist w₁ w₂) ∧
        (∀ w ∈ Cap Ω b, ∃ s ∈ T, dist w s < r_sep) := by
    intro k
    induction k with
    | zero =>
      intro S hk hwS hC hSep
      have hlt := hbound S hC hSep
      omega
    | succ k ih =>
      intro S hk hwS hC hSep
      by_cases hcov : ∀ w ∈ Cap Ω b, ∃ s ∈ S, dist w s < r_sep
      · exact ⟨S,hwS,hC,hSep,hcov⟩
      · push Not at hcov
        obtain ⟨w,hwC,hw_far⟩ := hcov
        have hw_notmem : w ∉ S := fun hwS' => by
          have := hw_far w hwS'; rw [dist_self] at this; linarith
        let S' : Finset (V d × V d) := insert w S
        have hS'_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hw_notmem
        have hS'_cap : ∀ u ∈ S', u ∈ Cap Ω b := fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | huS
          · exact hwC
          · exact hC u huS
        have hS'_sep : ∀ u₁ ∈ S', ∀ u₂ ∈ S', u₁ ≠ u₂ → r_sep ≤ dist u₁ u₂ := fun u₁ hu₁ u₂ hu₂ hne => by
          rcases Finset.mem_insert.mp hu₁ with rfl | hu₁S <;>
          rcases Finset.mem_insert.mp hu₂ with rfl | hu₂S
          · exact (hne rfl).elim
          · exact hw_far u₂ hu₂S
          · rw [dist_comm]; exact hw_far u₁ hu₁S
          · exact hSep u₁ hu₁S u₂ hu₂S hne
        exact ih S' (by omega) (Finset.mem_insert_of_mem hwS) hS'_cap hS'_sep
  obtain ⟨T,hwT,hTC,hTSep,hTCov⟩ := hgrow N_max {w_star} (Nat.sub_le _ _)
    (Finset.mem_singleton_self _) (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hw_star)
    (fun w₁ hw₁ w₂ hw₂ hne => by
      rw [Finset.mem_singleton.mp hw₁,Finset.mem_singleton.mp hw₂] at hne; exact (hne rfl).elim)
  exact ⟨T,hwT,hTC,hTSep,hTCov,separated_card_le hΩ hR hΩR hr_pos hr_le1 hTC hTSep⟩

/-- Iterative `2 * r_sep`-chain reachability in a finite net `S` starting from `w_*`. -/
private def reachNet {d : ℕ} (S : Finset (V d × V d)) (w_star : V d × V d) (r_sep : ℝ) :
    ℕ → Finset (V d × V d)
  | 0 => {w_star}
  | k + 1 => reachNet S w_star r_sep k ∪
      S.filter fun s => ∃ s' ∈ reachNet S w_star r_sep k, dist s s' < 2 * r_sep

private lemma reachNet_subset {d : ℕ} {S : Finset (V d × V d)} {w_star : V d × V d}
    (hwS : w_star ∈ S) (r_sep : ℝ) (k : ℕ) : reachNet S w_star r_sep k ⊆ S := by
  induction k with
  | zero => exact Finset.singleton_subset_iff.mpr hwS
  | succ k ih =>
    exact Finset.union_subset ih (Finset.filter_subset _ S)

private lemma reachNet_mono {d : ℕ} (S : Finset (V d × V d)) (w_star : V d × V d) (r_sep : ℝ)
    (k : ℕ) : reachNet S w_star r_sep k ⊆ reachNet S w_star r_sep (k + 1) :=
  Finset.subset_union_left

private lemma reachNet_complete {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) {b r_sep : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hr_pos : 0 < r_sep)
    {S : Finset (V d × V d)} {w_star : V d × V d} (hwS : w_star ∈ S)
    (hS_cap : ∀ w ∈ S, w ∈ Cap Ω b) (hS_cov : ∀ w ∈ Cap Ω b, ∃ s ∈ S, dist w s < r_sep) :
    reachNet S w_star r_sep S.card = S := by
  have hpre := cap_isPreconnected hΩ hconv hb0 hb1.le
  have hstep_or_done : ∀ k : ℕ, reachNet S w_star r_sep k = S ∨ k + 1 ≤ (reachNet S w_star r_sep k).card := by
    intro k
    induction k with
    | zero => exact Or.inr (by simp [reachNet])
    | succ k ih =>
      rcases ih with heq | hcard
      · left
        exact Finset.Subset.antisymm (reachNet_subset hwS r_sep (k + 1))
          (le_trans heq.symm.le (reachNet_mono S w_star r_sep k))
      · by_cases hsame : reachNet S w_star r_sep k = reachNet S w_star r_sep (k + 1)
        · left
          -- Connectedness forces `reachNet ... k = S` whenever one step adds nothing!
          have hsub_eq : reachNet S w_star r_sep k = S := by
            by_contra hne
            have hssub : reachNet S w_star r_sep k ⊂ S :=
              Finset.ssubset_iff_subset_ne.mpr ⟨reachNet_subset hwS r_sep k,hne⟩
            obtain ⟨s₂,hs₂S,hs₂_not⟩ := Finset.exists_of_ssubset hssub
            let U : Set (V d × V d) := ⋃ s ∈ reachNet S w_star r_sep k, ball s r_sep
            let W : Set (V d × V d) := ⋃ s ∈ S \ reachNet S w_star r_sep k, ball s r_sep
            have hU_open : IsOpen U := isOpen_biUnion fun _ _ => isOpen_ball
            have hW_open : IsOpen W := isOpen_biUnion fun _ _ => isOpen_ball
            have hcov : Cap Ω b ⊆ U ∪ W := fun w hw => by
              obtain ⟨s,hsS,hds⟩ := hS_cov w hw
              by_cases hsR : s ∈ reachNet S w_star r_sep k
              · exact Or.inl (mem_biUnion hsR (mem_ball.mpr hds))
              · exact Or.inr (mem_biUnion (Finset.mem_sdiff.mpr ⟨hsS,hsR⟩) (mem_ball.mpr hds))
            have hw_in_R : w_star ∈ reachNet S w_star r_sep k := by
              clear hssub hne hsame hcard hs₂S hs₂_not U W hU_open hW_open hcov
              induction k with
              | zero => exact Finset.mem_singleton_self _
              | succ m ihm => exact reachNet_mono S w_star r_sep m ihm
            have hneU : (Cap Ω b ∩ U).Nonempty :=
              ⟨w_star,hS_cap w_star hwS,mem_biUnion hw_in_R (mem_ball_self hr_pos)⟩
            have hneW : (Cap Ω b ∩ W).Nonempty :=
              ⟨s₂,hS_cap s₂ hs₂S,mem_biUnion (Finset.mem_sdiff.mpr ⟨hs₂S,hs₂_not⟩) (mem_ball_self hr_pos)⟩
            obtain ⟨w,_,hwU,hwW⟩ := hpre U W hU_open hW_open hcov hneU hneW
            obtain ⟨s₁,hs₁R,hws₁⟩ := mem_iUnion₂.mp hwU
            obtain ⟨s₃,hs₃D,hws₃⟩ := mem_iUnion₂.mp hwW
            obtain ⟨hs₃S,hs₃_not⟩ := Finset.mem_sdiff.mp hs₃D
            have hdist13 : dist s₃ s₁ < 2 * r_sep := by
              calc dist s₃ s₁ ≤ dist s₃ w + dist w s₁ := dist_triangle _ _ _
                _ < r_sep + r_sep := add_lt_add (by rw [dist_comm]; exact mem_ball.mp hws₃) (mem_ball.mp hws₁)
                _ = 2 * r_sep := by ring
            have hs₃_next : s₃ ∈ reachNet S w_star r_sep (k + 1) :=
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs₃S,s₁,hs₁R,hdist13⟩)
            rw [← hsame] at hs₃_next
            exact hs₃_not hs₃_next
          exact hsame ▸ hsub_eq
        · right
          have hss : reachNet S w_star r_sep k ⊂ reachNet S w_star r_sep (k + 1) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨reachNet_mono S w_star r_sep k,hsame⟩
          have hlt := Finset.card_lt_card hss
          omega
  rcases hstep_or_done S.card with heq | hcard
  · exact heq
  · have hle : (reachNet S w_star r_sep S.card).card ≤ S.card :=
      Finset.card_le_card (reachNet_subset hwS r_sep S.card)
    omega

/-! ## Single-chart logarithmic integral, subball propagation & Markov sublevel bound -/

/-- Lipschitz constant of `x ↦ inc Ω (ch.Ψ x)` on a small chart ball. -/
private lemma chart_inc_lip {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (cd : ComplexBoundaryData d Ω) {δ_ch C_ch : ℝ}
    {p₀ : V d × V d} (ch : BoundaryChart d Ω cd δ_ch C_ch p₀)
    {x₀ : V (2 * (d - 1))} {r : ℝ} (hball : ball x₀ r ⊆ ball (0 : V (2 * (d - 1))) δ_ch)
    (hr_δ : 4 * r < cd.δ_c)
    {x : V (2 * (d - 1))} (hx : x ∈ ball x₀ r) (hx₀ : x₀ ∈ ball x₀ r) :
    |inc Ω (ch.Ψ x) - inc Ω (ch.Ψ x₀)| ≤ (2 * Real.sqrt d * cd.M_c + 2) * ‖x - x₀‖ := by
  have hm1 := ch.mem_bdry x (hball hx)
  have hm2 := ch.mem_bdry x₀ (hball hx₀)
  have hdist12 := ch.lip_hi x (hball hx) x₀ (hball hx₀)
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm] at hdist12
  have hdy : ‖(ch.Ψ x).1 - (ch.Ψ x₀).1‖ ≤ 2 * ‖x - x₀‖ := (le_max_left _ _).trans hdist12
  have hdu : ‖(ch.Ψ x).2 - (ch.Ψ x₀).2‖ ≤ 2 * ‖x - x₀‖ := (le_max_right _ _).trans hdist12
  have hdx : ‖x - x₀‖ < r := by simpa [mem_ball,dist_eq_norm] using hx
  have hdy_δ : ‖(ch.Ψ x).1 - (ch.Ψ x₀).1‖ < cd.δ_c := by linarith only [hdy,hdx,hr_δ,norm_nonneg (x - x₀)]
  have hM0 : 0 ≤ cd.M_c := by linarith [cd.hM_c]
  have hn_lip : ‖normal Ω (ch.Ψ x).1 - normal Ω (ch.Ψ x₀).1‖ ≤
      Real.sqrt d * cd.M_c * ‖(ch.Ψ x).1 - (ch.Ψ x₀).1‖ := by
    have h1 := cd.nC_lip (ch.Ψ x₀).1 hm2.1 (r2c (ch.Ψ x).1) (by
      rw [mem_ball,dist_eq_norm,← r2c_sub]; exact (norm_r2c_le _).trans_lt hdy_δ)
      (r2c (ch.Ψ x₀).1) (mem_ball_self cd.hδ_c)
    rw [cd.real_nC _ hm1.1,cd.real_nC _ hm2.1,← r2c_sub,← r2c_sub] at h1
    calc _ ≤ Real.sqrt d * ‖r2c (normal Ω (ch.Ψ x).1 - normal Ω (ch.Ψ x₀).1)‖ := norm_le_sqrt_mul_norm_r2c _
      _ ≤ Real.sqrt d * (cd.M_c * ‖r2c ((ch.Ψ x).1 - (ch.Ψ x₀).1)‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg d)
      _ ≤ Real.sqrt d * (cd.M_c * ‖(ch.Ψ x).1 - (ch.Ψ x₀).1‖) := by gcongr; exact norm_r2c_le _
      _ = Real.sqrt d * cd.M_c * ‖(ch.Ψ x).1 - (ch.Ψ x₀).1‖ := by ring
  have hsplit : inc Ω (ch.Ψ x) - inc Ω (ch.Ψ x₀) =
      -(⟪(ch.Ψ x).2 - (ch.Ψ x₀).2, normal Ω (ch.Ψ x).1⟫ +
        ⟪(ch.Ψ x₀).2, normal Ω (ch.Ψ x).1 - normal Ω (ch.Ψ x₀).1⟫) := by
    unfold inc; rw [inner_sub_left,inner_sub_right]; ring
  rw [hsplit,abs_neg]
  have ha : |⟪(ch.Ψ x).2 - (ch.Ψ x₀).2, normal Ω (ch.Ψ x).1⟫| ≤ 2 * ‖x - x₀‖ := by
    have h1 := abs_real_inner_le_norm ((ch.Ψ x).2 - (ch.Ψ x₀).2) (normal Ω (ch.Ψ x).1)
    rw [normal_norm hΩ hm1.1,mul_one] at h1; exact h1.trans hdu
  have hb : |⟪(ch.Ψ x₀).2, normal Ω (ch.Ψ x).1 - normal Ω (ch.Ψ x₀).1⟫| ≤
      2 * Real.sqrt d * cd.M_c * ‖x - x₀‖ := by
    have h1 := abs_real_inner_le_norm (ch.Ψ x₀).2 (normal Ω (ch.Ψ x).1 - normal Ω (ch.Ψ x₀).1)
    rw [hm2.2,one_mul] at h1
    exact h1.trans (hn_lip.trans ((mul_le_mul_of_nonneg_left hdy (by positivity)).trans_eq (by ring)))
  exact (abs_add_le _ _).trans (by linarith only [ha,hb])

/-- Normalized coordinate displacement function on `ball x' (2 * ϱ)` in a boundary chart. -/
def chartDispCoord {d : ℕ} {Ω : Set (V d)} {cd : ComplexBoundaryData d Ω} {δ_ch C_ch : ℝ}
    {p₀ : V d × V d} (ch : BoundaryChart d Ω cd δ_ch C_ch p₀)
    (q : ℕ) (i : Fin d) (M_bd : ℝ) (x' : V (2 * (d - 1))) (ϱ : ℝ) : V (2 * (d - 1)) → ℝ :=
  (ball x' (2 * ϱ)).indicator fun y => ((billiardIter Ω q (ch.Ψ y)).1 - (ch.Ψ y).1) i / M_bd

/-- Apply `analytic_ball_log_lintegral` to a single coordinate of `B^q - id` in a boundary chart. -/
private lemma chart_coord_log_lintegral {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    (cd : ComplexBoundaryData d Ω) {δ_ch C_ch K₀ C_ext M_bd : ℝ}
    (hδ_ch : 0 < δ_ch) (hM_bd : 1 ≤ M_bd)
    (hext : ∀ (L q : ℕ), 1 ≤ L → q ≤ L →
      ∀ {w₀ : V d × V d}, Inward Ω w₀ → Real.exp (-K₀ * (L : ℝ)) ≤ inc Ω w₀ →
      ∀ {U : Set ℂ} {y v : ℂ → CV d}, IsOpen U →
        DifferentiableOn ℂ y U → DifferentiableOn ℂ v U →
        (∀ z ∈ U, cd.rC (y z) = 0) →
        (∀ z ∈ U, ‖y z - r2c w₀.1‖ < Real.exp (-C_ext * (L : ℝ) ^ kappa Ω)) →
        (∀ z ∈ U, ‖v z - r2c w₀.2‖ < Real.exp (-C_ext * (L : ℝ) ^ kappa Ω)) →
        ∃ y_q v_q : ℂ → CV d,
          DifferentiableOn ℂ y_q U ∧ DifferentiableOn ℂ v_q U ∧
          (∀ z ∈ U, ‖y_q z - y z‖ ≤ M_bd ∧ ‖v_q z - v z‖ ≤ M_bd) ∧
          (∀ z ∈ U, ∀ w : V d × V d, Inward Ω w →
            y z = r2c w.1 → v z = r2c w.2 →
            y_q z = r2c (billiardIter Ω q w).1 ∧ v_q z = r2c (billiardIter Ω q w).2))
    {p₀ : V d × V d} (ch : BoundaryChart d Ω cd δ_ch C_ch p₀)
    {L q : ℕ} (hL1 : 1 ≤ L) (hqL : q ≤ L)
    {ϱ H : ℝ} (hϱ_pos : 0 < ϱ) (hϱ_δ : ϱ ≤ δ_ch / 32) (hϱ_cd : 8 * ϱ < cd.δ_c)
    (hϱ_ext : C_ch * ϱ < Real.exp (-C_ext * (L : ℝ) ^ kappa Ω))
    (hϱ_inc : 4 * (2 * Real.sqrt d * cd.M_c + 2) * ϱ ≤ Real.exp (-K₀ * (L : ℝ)))
    (hH : 1 ≤ H)
    {x' : V (2 * (d - 1))} (hx' : x' ∈ ball (0 : V (2 * (d - 1))) (δ_ch / 16))
    (hcap' : ch.Ψ x' ∈ Cap Ω (Real.exp (-K₀ * (L : ℝ))))
    (i : Fin d)
    (hval0 : Real.exp (-H) ≤ |((billiardIter Ω q (ch.Ψ x')).1 - (ch.Ψ x').1) i| / M_bd) :
    Measurable (chartDispCoord ch q i M_bd x' ϱ) ∧
      ∫⁻ y in ball x' ϱ, negLog (chartDispCoord ch q i M_bd x' ϱ y) ∂volume ≤
        ENNReal.ofReal (1540 * ((2 * (d - 1) : ℕ) : ℝ) * H) * volume (ball x' ϱ) := by
  have hd : 2 ≤ d := hΩ.1
  have hm1 : 1 ≤ 2 * (d - 1) := by omega
  have hbL_pos : 0 < Real.exp (-K₀ * (L : ℝ)) := Real.exp_pos _
  have h2ball_sub : ball x' (2 * ϱ) ⊆ ball (0 : V (2 * (d - 1))) δ_ch := fun y hy => by
    rw [mem_ball,dist_eq_norm,sub_zero]
    have hx'n : ‖x'‖ < δ_ch / 16 := by simpa [mem_ball,dist_eq_norm] using hx'
    have hyn : ‖y - x'‖ < 2 * ϱ := by simpa [mem_ball,dist_eq_norm] using hy
    calc ‖y‖ ≤ ‖y - x'‖ + ‖x'‖ := by simpa [sub_add_cancel] using norm_add_le (y - x') x'
      _ < 2 * ϱ + δ_ch / 16 := add_lt_add hyn hx'n
      _ ≤ δ_ch := by linarith only [hϱ_δ,hδ_ch]
  have h2ball_inw : ∀ y ∈ ball x' (2 * ϱ), Inward Ω (ch.Ψ y) := fun y hy => by
    have hbd := ch.mem_bdry y (h2ball_sub hy)
    have hlip := chart_inc_lip hΩ cd ch h2ball_sub (by linarith only [hϱ_cd]) hy (mem_ball_self (by positivity))
    have hdx : ‖y - x'‖ < 2 * ϱ := by simpa [mem_ball,dist_eq_norm] using hy
    have hinc_ge : Real.exp (-K₀ * (L : ℝ)) / 2 < inc Ω (ch.Ψ y) := by
      have h1 := (abs_le.mp hlip).1
      have hL_pos : 0 < 2 * Real.sqrt d * cd.M_c + 2 := by have := cd.hM_c; positivity
      have h2 : (2 * Real.sqrt d * cd.M_c + 2) * ‖y - x'‖ < (2 * Real.sqrt d * cd.M_c + 2) * (2 * ϱ) :=
        mul_lt_mul_of_pos_left hdx hL_pos
      linarith only [h1,h2,hϱ_inc,hcap'.2.2,hbL_pos]
    refine ⟨hbd.1,hbd.2,?_⟩
    unfold inc at hinc_ge; linarith only [hinc_ge,hbL_pos]
  -- Measurability of `chartDispCoord` via `ContinuousOn` on open `ball x' (2 * ϱ)`
  have hΨ_cont : ContinuousOn ch.Ψ (ball x' (2 * ϱ)) := fun y hy => by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    exact ⟨ε / 2,by positivity,fun z hz hdz => by
      have h1 := ch.lip_hi z (h2ball_sub hz) y (h2ball_sub hy)
      rw [dist_eq_norm] at hdz; linarith only [h1,hdz]⟩
  have hdisp_cont : ContinuousOn (fun y => ((billiardIter Ω q (ch.Ψ y)).1 - (ch.Ψ y).1) i / M_bd)
      (ball x' (2 * ϱ)) := by
    have hiter : ContinuousOn (fun y => billiardIter Ω q (ch.Ψ y)) (ball x' (2 * ϱ)) :=
      (billiardIter_continuousOn_inward hΩ hconv hana cd q).comp hΨ_cont h2ball_inw
    have hsub : ContinuousOn (fun y => (billiardIter Ω q (ch.Ψ y)).1 - (ch.Ψ y).1) (ball x' (2 * ϱ)) :=
      (continuous_fst.comp_continuousOn hiter).sub (continuous_fst.comp_continuousOn hΨ_cont)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hsub).div_const M_bd
  have hg_meas : Measurable (chartDispCoord ch q i M_bd x' ϱ) :=
    measurable_indicator_of_continuousOn_open isOpen_ball hdisp_cont
  have hMabs : |M_bd| = M_bd := abs_of_pos (by linarith only [hM_bd])
  have hg0 : Real.exp (-H) ≤ |chartDispCoord ch q i M_bd x' ϱ x'| := by
    dsimp only [chartDispCoord]
    rw [indicator_of_mem (mem_ball_self (by positivity)),abs_div,hMabs]
    exact hval0
  -- Holomorphic ray extension on `ball (0 : ℂ) 6`
  have hg_ext : ∀ u : V (2 * (d - 1)), ‖u‖ = 1 →
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 6) ∧
        (∀ z ∈ ball (0 : ℂ) 6, ‖f z‖ ≤ 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, f t = (chartDispCoord ch q i M_bd x' ϱ (x' + (ϱ * t) • u) : ℂ)) := by
    intro u hu1
    have hx'2 : x' ∈ ball (0 : V (2 * (d - 1))) (δ_ch / 2) :=
      ball_subset_ball (by linarith only [hδ_ch]) hx'
    obtain ⟨y_hol,u_hol,hy_hol,hu_hol,hr0,hdev,hreal⟩ :=
      ch.lift x' u hx'2 hu1 ϱ hϱ_pos (by linarith only [hϱ_δ,hδ_ch])
    have hw'_inw : Inward Ω (ch.Ψ x') := h2ball_inw x' (mem_ball_self (by positivity))
    obtain ⟨y_q,_,hyq_hol,_,hbd_q,hreal_q⟩ :=
      hext L q hL1 hqL hw'_inw hcap'.2.2 isOpen_ball hy_hol hu_hol hr0
        (fun z hz => (hdev z hz).1.trans_lt hϱ_ext)
        (fun z hz => (hdev z hz).2.trans_lt hϱ_ext)
    refine ⟨fun z => ((y_q z - y_hol z) i) / (M_bd : ℂ),?_,?_,?_⟩
    · have hd1 : DifferentiableOn ℂ (fun z => (y_q z - y_hol z) i) (ball 0 6) :=
        (differentiableOn_cv_iff.mp (hyq_hol.sub hy_hol)) i
      exact hd1.div_const (M_bd : ℂ)
    · intro z hz
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith only [hM_bd])]
      rw [div_le_one (by linarith only [hM_bd])]
      exact (norm_le_pi_norm (y_q z - y_hol z) i).trans (hbd_q z hz).1
    · intro t ht
      have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) 6 := by
        rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]; linarith only [ht.2]
      have hyt_in : x' + (ϱ * t) • u ∈ ball x' (2 * ϱ) := by
        rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hϱ_pos.le ht.1),hu1,mul_one]
        nlinarith only [hϱ_pos,ht.2]
      have hw_inw : Inward Ω (ch.Ψ (x' + (ϱ * t) • u)) := h2ball_inw _ hyt_in
      obtain ⟨hry,hru⟩ := hreal t ht
      obtain ⟨hyq_eq,_⟩ := hreal_q (t : ℂ) ht_ball (ch.Ψ (x' + (ϱ * t) • u)) hw_inw hry hru
      dsimp only [chartDispCoord]
      rw [indicator_of_mem hyt_in,Complex.ofReal_div]
      congr 1
      rw [hyq_eq,hry]
      simp [r2c,Pi.sub_apply]
  exact ⟨hg_meas,analytic_ball_log_lintegral hm1 hϱ_pos hH hg_meas hg0 hg_ext⟩

/-- Extract a point in any sub-ball `B₁ = ball x₁ r₁ ⊆ ball x' ϱ` where `|g|` stays bounded below. -/
private lemma subball_witness_of_log_lintegral {m : ℕ} (hm : 1 ≤ m) {x' x₁ : V m} {ϱ r₁ H : ℝ}
    (hϱ : 0 < ϱ) (hr₁ : 0 < r₁) (hH : 1 ≤ H) (hsub : ball x₁ r₁ ⊆ ball x' ϱ)
    {g : V m → ℝ}
    (hlint : ∫⁻ y in ball x' ϱ, negLog (g y) ∂volume ≤
      ENNReal.ofReal (1540 * (m : ℝ) * H) * volume (ball x' ϱ)) :
    ∃ y₁ ∈ ball x₁ r₁,
      Real.exp (-((1540 * (m : ℝ) * (ϱ / r₁) ^ m + 2) * H)) ≤ |g y₁| := by
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have : Nontrivial (V m) := inferInstance
  let Λ : ℝ := 1540 * (m : ℝ) * (ϱ / r₁) ^ m + 2
  have hΛ_pos : 0 < Λ := by dsimp only [Λ]; positivity
  by_contra hall
  push Not at hall
  have hge : ∀ y ∈ ball x₁ r₁, ENNReal.ofReal (Λ * H) ≤ negLog (g y) := fun y hy => by
    have hlt := hall y hy
    unfold negLog
    by_cases h0 : g y = 0
    · simp [h0]
    · simp only [h0,↓reduceIte]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.log_inv]
      have hlog : Real.log |g y| < -(Λ * H) := by
        rw [Real.log_lt_iff_lt_exp (abs_pos.mpr h0)]; exact hlt
      linarith only [hlog]
  have hdim : Module.finrank ℝ (V m) = m := finrank_euclideanSpace_fin
  have hvol_eq : volume (ball x' ϱ) = ENNReal.ofReal ((ϱ / r₁) ^ m) * volume (ball x₁ r₁) := by
    rw [Measure.addHaar_ball volume x' hϱ.le,Measure.addHaar_ball volume x₁ hr₁.le,hdim,
      ← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    congr 2; rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero m hr₁.ne')]
  have hlow : ENNReal.ofReal (Λ * H) * volume (ball x₁ r₁) ≤
      ENNReal.ofReal (1540 * (m : ℝ) * (ϱ / r₁) ^ m * H) * volume (ball x₁ r₁) := by
    calc ENNReal.ofReal (Λ * H) * volume (ball x₁ r₁)
        = ∫⁻ _y in ball x₁ r₁, ENNReal.ofReal (Λ * H) ∂volume := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ y in ball x₁ r₁, negLog (g y) ∂volume :=
            setLIntegral_mono' measurableSet_ball hge
      _ ≤ ∫⁻ y in ball x' ϱ, negLog (g y) ∂volume := lintegral_mono_set hsub
      _ ≤ ENNReal.ofReal (1540 * (m : ℝ) * H) * volume (ball x' ϱ) := hlint
      _ = ENNReal.ofReal (1540 * (m : ℝ) * H) * (ENNReal.ofReal ((ϱ / r₁) ^ m) * volume (ball x₁ r₁)) := by
            rw [hvol_eq]
      _ = ENNReal.ofReal (1540 * (m : ℝ) * (ϱ / r₁) ^ m * H) * volume (ball x₁ r₁) := by
            rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  have hV_ne0 : volume (ball x₁ r₁) ≠ 0 := (isOpen_ball.measure_pos volume (nonempty_ball.mpr hr₁)).ne'
  have hV_ne_top : volume (ball x₁ r₁) ≠ ⊤ := measure_ball_lt_top.ne
  have hcancel := (ENNReal.mul_le_mul_iff_left hV_ne0 hV_ne_top).mp hlow
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
  dsimp only [Λ] at hreal; nlinarith only [hreal,hH]

/-- Markov sublevel measure bound from `analytic_ball_log_lintegral`. -/
private lemma markov_sublevel_of_log_lintegral {m : ℕ} {x' : V m} {ϱ H η M_bd : ℝ}
    (_hH : 1 ≤ H) (hη : 0 < η) (hηM : η < M_bd) {g : V m → ℝ}
    (hg_meas : Measurable g)
    (hlint : ∫⁻ y in ball x' ϱ, negLog (g y) ∂volume ≤
      ENNReal.ofReal (1540 * (m : ℝ) * H) * volume (ball x' ϱ)) :
    volume {y ∈ ball x' ϱ | |g y| ≤ η / M_bd} ≤
      ENNReal.ofReal (1540 * (m : ℝ) * H / Real.log (M_bd / η)) * volume (ball x' ϱ) := by
  have hM_pos : 0 < M_bd := lt_trans hη hηM
  have hlog_pos : 0 < Real.log (M_bd / η) := Real.log_pos ((one_lt_div hη).mpr hηM)
  let S_sub : Set (V m) := {y ∈ ball x' ϱ | |g y| ≤ η / M_bd}
  have hS_meas : MeasurableSet S_sub :=
    measurableSet_ball.inter (measurableSet_le hg_meas.abs measurable_const)
  have hge : ∀ y ∈ S_sub, ENNReal.ofReal (Real.log (M_bd / η)) ≤ negLog (g y) := fun y hy => by
    unfold negLog
    by_cases h0 : g y = 0
    · simp [h0]
    · simp only [h0,↓reduceIte]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.log_inv]
      have hlog : Real.log |g y| ≤ Real.log (η / M_bd) :=
        Real.log_le_log (abs_pos.mpr h0) hy.2
      have hinv : -Real.log (η / M_bd) = Real.log (M_bd / η) := by
        rw [← Real.log_inv,inv_div]
      linarith only [hlog,hinv]
  have hmark : ENNReal.ofReal (Real.log (M_bd / η)) * volume S_sub ≤
      ENNReal.ofReal (1540 * (m : ℝ) * H) * volume (ball x' ϱ) := by
    calc ENNReal.ofReal (Real.log (M_bd / η)) * volume S_sub
        = ∫⁻ _y in S_sub, ENNReal.ofReal (Real.log (M_bd / η)) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in S_sub, negLog (g y) ∂volume := setLIntegral_mono' hS_meas hge
      _ ≤ ∫⁻ y in ball x' ϱ, negLog (g y) ∂volume := lintegral_mono_set fun _ hy => hy.1
      _ ≤ ENNReal.ofReal (1540 * (m : ℝ) * H) * volume (ball x' ϱ) := hlint
  have hlog_ne0 : ENNReal.ofReal (Real.log (M_bd / η)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hlog_pos).ne'
  rw [← ENNReal.mul_le_mul_iff_right hlog_ne0 ENNReal.ofReal_ne_top]
  refine hmark.trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul hlog_pos.le,mul_div_cancel₀ _ hlog_pos.ne']

/-! ## Cap sublevel suspension bound & main theorem `analytic_tubes` -/

/-- Uniform double-exponential cap sublevel suspension measure bound on `Cap Ω (exp (-K₀ L))`. -/
private lemma cap_sublevel_susp_bound {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    {D : ℝ} (hD : 0 < D) :
    ∃ (K₀ C_cap M_bd : ℝ), 1 ≤ K₀ ∧ 1 ≤ C_cap ∧ 1 ≤ M_bd ∧
      ∀ (L q : ℕ), 2 ≤ L → q ≤ L → 1 ≤ q →
        ∀ {η : ℝ}, 0 < η → η < M_bd →
          liouville Ω {z : State d | ∃ w ∈ Cap Ω (Real.exp (-K₀ * (L : ℝ))),
            ∃ τ ∈ Ioo (0 : ℝ) D, z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧
            ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} ≤
          ENNReal.ofReal (C_cap * Real.exp (Real.exp (C_cap * (L : ℝ) ^ kappa Ω)) /
            Real.log (M_bd / η)) := by
  have hd : 2 ≤ d := hΩ.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsqd : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
  obtain ⟨RΩ,hRΩ⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
  let R_tot : ℝ := max 1 RΩ
  have hR_tot : 1 ≤ R_tot := le_max_left _ _
  have hΩR : Ω ⊆ closedBall (0 : V d) R_tot := hRΩ.trans (closedBall_subset_closedBall (le_max_right _ _))
  obtain ⟨cd⟩ := exists_complex_boundary_data hΩ hana
  obtain ⟨δ_ch,C_ch,hδ_ch,hδ_ch1,hC_ch,hcharts⟩ := exists_uniform_boundary_charts hΩ cd
  obtain ⟨M_at,p_a,ch,hatlas⟩ := exists_finite_boundary_atlas hΩ cd hδ_ch hcharts
  obtain ⟨c_sub,r_cap,hc_sub,hc_sub_le,hr_cap,hsubball⟩ := cap_ball_subball hΩ cd hδ_ch hδ_ch1
  obtain ⟨K₀,c_w,hK₀,hc_w,hwitness⟩ := grazing_witness hΩ hconv hana
  obtain ⟨C_ext,M_bd,hC_ext,hM_bd,hext⟩ := iterate_complex_extension hΩ hconv hana cd (K₀ := K₀) (by linarith)
  have hMabs : |M_bd| = M_bd := abs_of_pos (by linarith only [hM_bd])
  let m : ℕ := 2 * (d - 1)
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have : Nontrivial (V m) := inferInstance
  let L_inc : ℝ := 2 * Real.sqrt d * cd.M_c + 2
  have hL_inc_pos : 0 < L_inc := by dsimp only [L_inc]; have := cd.hM_c; positivity
  let C_rad : ℝ := C_ext + K₀ + max 0 (Real.log C_ch) + max 0 (Real.log (4 * L_inc)) +
    max 0 (Real.log (128 / δ_ch)) + max 0 (Real.log (1 / r_cap)) +
    max 0 (Real.log (16 / cd.δ_c)) + 4
  have hC_rad_ge1 : 1 ≤ C_rad := by
    dsimp only [C_rad]
    have := le_max_left (0 : ℝ) (Real.log C_ch)
    have := le_max_left (0 : ℝ) (Real.log (4 * L_inc))
    have := le_max_left (0 : ℝ) (Real.log (128 / δ_ch))
    have := le_max_left (0 : ℝ) (Real.log (1 / r_cap))
    have := le_max_left (0 : ℝ) (Real.log (16 / cd.δ_c))
    linarith only [hC_ext,hK₀,‹0 ≤ max 0 (Real.log C_ch)›,‹0 ≤ max 0 (Real.log (4 * L_inc))›,
      ‹0 ≤ max 0 (Real.log (128 / δ_ch))›,‹0 ≤ max 0 (Real.log (1 / r_cap))›,
      ‹0 ≤ max 0 (Real.log (16 / cd.δ_c))›]
  let Λ : ℝ := 1540 * (m : ℝ) * (32 / c_sub) ^ m + 2
  have hΛ_ge2 : 2 ≤ Λ := by
    have hnn : 0 ≤ 1540 * (m : ℝ) * (32 / c_sub) ^ m := by positivity
    dsimp only [Λ]; linarith only [hnn]
  let K_Φ : ℝ := 3 + 2 * D + 12 * (d : ℝ)
  let V₁ : ℝ := (volume (ball (0 : V m) 1)).toReal
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let C_susp : ℝ := (d : ℝ) * K_Φ ^ (d + (d - 1)) * D * (1540 * (m : ℝ)) * (V₁ + 1) + 1
  have hC_susp_ge1 : 1 ≤ C_susp := by
    have hnn : 0 ≤ (d : ℝ) * K_Φ ^ (d + (d - 1)) * D * (1540 * (m : ℝ)) * (V₁ + 1) := by dsimp only [K_Φ]; positivity
    dsimp only [C_susp]; linarith only [hnn]
  let C_pack : ℝ := max 1 (2 * (d : ℝ) * (max 0 (Real.log (64 * (R_tot + 1))) + C_rad) + 1)
  have hC_pack_ge1 : 1 ≤ C_pack := le_max_left _ _
  let C_H0 : ℝ := K₀ + max 0 (Real.log (Real.sqrt d * M_bd / c_w)) + 2
  have hC_H0_ge1 : 1 ≤ C_H0 := by
    dsimp only [C_H0]; linarith only [hK₀,le_max_left (0 : ℝ) (Real.log (Real.sqrt d * M_bd / c_w))]
  let C_cap : ℝ := max 1 (C_susp + C_pack + C_H0 + max 0 (Real.log Λ) + 10)
  have hC_cap_ge1 : 1 ≤ C_cap := le_max_left _ _
  refine ⟨K₀,C_cap,M_bd,hK₀,hC_cap_ge1,hM_bd,fun L q hL2 hqL hq1 η hη hηM => ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
  have hkap_pos : 1 ≤ kappa Ω := kappa_pos Ω
  have hLkap_geL : (L : ℝ) ≤ (L : ℝ) ^ kappa Ω := by
    have h1 : (L : ℝ) ^ 1 ≤ (L : ℝ) ^ kappa Ω := pow_le_pow_right₀ hL_ge1 hkap_pos
    simpa using h1
  have hLkap_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ kappa Ω := hL_ge1.trans hLkap_geL
  let b_L : ℝ := Real.exp (-K₀ * (L : ℝ))
  let ϱ_L : ℝ := Real.exp (-C_rad * (L : ℝ) ^ kappa Ω)
  let r_sep : ℝ := ϱ_L / 32
  have hbL_pos : 0 < b_L := Real.exp_pos _
  have hbL_le4 : b_L ≤ 1 / 4 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [he1,this]
    have h1 : Real.exp (-K₀ * (L : ℝ)) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by nlinarith only [hK₀,hL_ge2])
    rw [Real.exp_neg] at h1
    have h2 : (Real.exp 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he2
    linarith only [h1,h2]
  have hbL_lt1 : b_L < 1 := by linarith only [hbL_le4]
  have hϱ_pos : 0 < ϱ_L := Real.exp_pos _
  have hr_sep_pos : 0 < r_sep := by dsimp only [r_sep]; positivity
  -- Verify all smallness bounds on `ϱ_L`
  have hexp_le_of_log : ∀ {A X : ℝ}, 0 < X → max 0 (Real.log X) ≤ A → Real.exp (-A) ≤ X⁻¹ := fun {A X} hX hA => by
    have h1 : Real.log X ≤ A := (le_max_right 0 (Real.log X)).trans hA
    calc Real.exp (-A) ≤ Real.exp (-Real.log X) := Real.exp_le_exp.mpr (by linarith)
      _ = X⁻¹ := by rw [Real.exp_neg,Real.exp_log hX]
  have hCrad_mul : ∀ a : ℝ, 0 ≤ a → a ≤ C_rad → a ≤ C_rad * (L : ℝ) ^ kappa Ω := fun a ha hle =>
    hle.trans (le_mul_of_one_le_right (by linarith only [hC_rad_ge1]) hLkap_ge1)
  have hϱ_eq : ϱ_L = Real.exp (-(C_rad * (L : ℝ) ^ kappa Ω)) := by dsimp only [ϱ_L]; congr 1; ring
  have hϱ_δ128 : ϱ_L ≤ δ_ch / 128 := by
    have h1 := hexp_le_of_log (A := C_rad * (L : ℝ) ^ kappa Ω) (X := 128 / δ_ch) (by positivity)
      (hCrad_mul _ (le_max_left _ _) (by
        dsimp only [C_rad]
        have := le_max_left (0 : ℝ) (Real.log C_ch)
        have := le_max_left (0 : ℝ) (Real.log (4 * L_inc))
        have := le_max_left (0 : ℝ) (Real.log (1 / r_cap))
        have := le_max_left (0 : ℝ) (Real.log (16 / cd.δ_c))
        linarith only [hC_ext,hK₀,‹0 ≤ max 0 (Real.log C_ch)›,‹0 ≤ max 0 (Real.log (4 * L_inc))›,
          ‹0 ≤ max 0 (Real.log (1 / r_cap))›,‹0 ≤ max 0 (Real.log (16 / cd.δ_c))›]))
    rw [inv_div] at h1; rw [hϱ_eq]; exact h1
  have hϱ_rcap : ϱ_L ≤ r_cap := by
    have h1 := hexp_le_of_log (A := C_rad * (L : ℝ) ^ kappa Ω) (X := 1 / r_cap) (by positivity)
      (hCrad_mul _ (le_max_left _ _) (by
        dsimp only [C_rad]
        have := le_max_left (0 : ℝ) (Real.log C_ch)
        have := le_max_left (0 : ℝ) (Real.log (4 * L_inc))
        have := le_max_left (0 : ℝ) (Real.log (128 / δ_ch))
        have := le_max_left (0 : ℝ) (Real.log (16 / cd.δ_c))
        linarith only [hC_ext,hK₀,‹0 ≤ max 0 (Real.log C_ch)›,‹0 ≤ max 0 (Real.log (4 * L_inc))›,
          ‹0 ≤ max 0 (Real.log (128 / δ_ch))›,‹0 ≤ max 0 (Real.log (16 / cd.δ_c))›]))
    rw [hϱ_eq]; simpa [one_div] using h1
  have hϱ_cd : 8 * ϱ_L < cd.δ_c := by
    have hδcd : 0 < cd.δ_c := cd.hδ_c
    have h1 := hexp_le_of_log (A := C_rad * (L : ℝ) ^ kappa Ω) (X := 16 / cd.δ_c) (by positivity)
      (hCrad_mul _ (le_max_left _ _) (by
        dsimp only [C_rad]
        have := le_max_left (0 : ℝ) (Real.log C_ch)
        have := le_max_left (0 : ℝ) (Real.log (4 * L_inc))
        have := le_max_left (0 : ℝ) (Real.log (128 / δ_ch))
        have := le_max_left (0 : ℝ) (Real.log (1 / r_cap))
        linarith only [hC_ext,hK₀,‹0 ≤ max 0 (Real.log C_ch)›,‹0 ≤ max 0 (Real.log (4 * L_inc))›,
          ‹0 ≤ max 0 (Real.log (128 / δ_ch))›,‹0 ≤ max 0 (Real.log (1 / r_cap))›]))
    rw [inv_div] at h1; rw [hϱ_eq]; linarith only [h1,hδcd]
  have hϱ_ext : C_ch * ϱ_L < Real.exp (-C_ext * (L : ℝ) ^ kappa Ω) := by
    have hlogC : Real.log C_ch ≤ max 0 (Real.log C_ch) := le_max_right _ _
    have h1 : Real.log C_ch + (-C_rad * (L : ℝ) ^ kappa Ω) < -C_ext * (L : ℝ) ^ kappa Ω := by
      have hdiff : C_ext + max 0 (Real.log C_ch) + 1 ≤ C_rad := by
        dsimp only [C_rad]
        have := le_max_left (0 : ℝ) (Real.log (4 * L_inc))
        have := le_max_left (0 : ℝ) (Real.log (128 / δ_ch))
        have := le_max_left (0 : ℝ) (Real.log (1 / r_cap))
        have := le_max_left (0 : ℝ) (Real.log (16 / cd.δ_c))
        linarith only [hK₀,‹0 ≤ max 0 (Real.log (4 * L_inc))›,‹0 ≤ max 0 (Real.log (128 / δ_ch))›,
          ‹0 ≤ max 0 (Real.log (1 / r_cap))›,‹0 ≤ max 0 (Real.log (16 / cd.δ_c))›]
      have hm1 : (max 0 (Real.log C_ch) + 1) ≤ (max 0 (Real.log C_ch) + 1) * (L : ℝ) ^ kappa Ω :=
        le_mul_of_one_le_right (by linarith only [le_max_left (0 : ℝ) (Real.log C_ch)]) hLkap_ge1
      nlinarith only [hlogC,hdiff,hm1,hLkap_ge1]
    calc C_ch * ϱ_L = Real.exp (Real.log C_ch) * Real.exp (-C_rad * (L : ℝ) ^ kappa Ω) := by
          rw [Real.exp_log (by linarith only [hC_ch])]
      _ = Real.exp (Real.log C_ch + (-C_rad * (L : ℝ) ^ kappa Ω)) := (Real.exp_add _ _).symm
      _ < Real.exp (-C_ext * (L : ℝ) ^ kappa Ω) := Real.exp_lt_exp.mpr h1
  have hϱ_inc : 4 * L_inc * ϱ_L ≤ b_L := by
    have hlogL : Real.log (4 * L_inc) ≤ max 0 (Real.log (4 * L_inc)) := le_max_right _ _
    have hdiff : K₀ + max 0 (Real.log (4 * L_inc)) + 1 ≤ C_rad := by
      dsimp only [C_rad]
      have := le_max_left (0 : ℝ) (Real.log C_ch)
      have := le_max_left (0 : ℝ) (Real.log (128 / δ_ch))
      have := le_max_left (0 : ℝ) (Real.log (1 / r_cap))
      have := le_max_left (0 : ℝ) (Real.log (16 / cd.δ_c))
      linarith only [hC_ext,‹0 ≤ max 0 (Real.log C_ch)›,‹0 ≤ max 0 (Real.log (128 / δ_ch))›,
        ‹0 ≤ max 0 (Real.log (1 / r_cap))›,‹0 ≤ max 0 (Real.log (16 / cd.δ_c))›]
    have h1 : Real.log (4 * L_inc) + (-C_rad * (L : ℝ) ^ kappa Ω) ≤ -K₀ * (L : ℝ) := by
      have hm1 : (max 0 (Real.log (4 * L_inc))) ≤ max 0 (Real.log (4 * L_inc)) * (L : ℝ) ^ kappa Ω :=
        le_mul_of_one_le_right (le_max_left _ _) hLkap_ge1
      have hKL : K₀ * (L : ℝ) ≤ K₀ * (L : ℝ) ^ kappa Ω := mul_le_mul_of_nonneg_left hLkap_geL (by linarith)
      nlinarith only [hlogL,hdiff,hm1,hKL,hLkap_ge1]
    calc 4 * L_inc * ϱ_L = Real.exp (Real.log (4 * L_inc)) * Real.exp (-C_rad * (L : ℝ) ^ kappa Ω) := by
          rw [Real.exp_log (by positivity)]
      _ = Real.exp (Real.log (4 * L_inc) + (-C_rad * (L : ℝ) ^ kappa Ω)) := (Real.exp_add _ _).symm
      _ ≤ b_L := Real.exp_le_exp.mpr h1
  have hr_sep_le1 : r_sep ≤ 1 := by dsimp only [r_sep]; linarith only [hϱ_δ128,hδ_ch1]
  -- Grazing witness & maximal separated net `S`
  obtain ⟨w_star,hw_inw,hw_inc,hw_disp⟩ := hwitness L hL1
  have hw_cap : w_star ∈ Cap Ω b_L := ⟨hw_inw.1,hw_inw.2.1,hw_inc.symm.le⟩
  obtain ⟨S,hwS,hS_cap,_,hS_cov,hS_card⟩ :=
    exists_maximal_net hΩ hR_tot hΩR hr_sep_pos hr_sep_le1 hw_cap
  -- Initial coordinate witness at `w_star`
  let H₀ : ℝ := C_H0 * (L : ℝ)
  have hH₀_ge1 : 1 ≤ H₀ := by dsimp only [H₀]; nlinarith only [hC_H0_ge1,hL_ge1]
  have hw_coord : ∃ i : Fin d, Real.exp (-H₀) ≤ |((billiardIter Ω q w_star).1 - w_star.1) i| / M_bd := by
    have hdisp := hw_disp q hq1 hqL
    -- `‖v‖ ≤ √d * sup_i |v i|`
    have hex : ∃ i : Fin d, c_w * b_L / Real.sqrt d ≤ |((billiardIter Ω q w_star).1 - w_star.1) i| := by
      by_contra hall
      push Not at hall
      have hsq : ‖(billiardIter Ω q w_star).1 - w_star.1‖ ^ 2 < (c_w * b_L) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hlt : ∑ i : Fin d, ‖((billiardIter Ω q w_star).1 - w_star.1) i‖ ^ 2 <
            ∑ _i : Fin d, (c_w * b_L / Real.sqrt d) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0,by omega⟩⟩) fun i _ => by
            rw [Real.norm_eq_abs]
            exact pow_lt_pow_left₀ (hall i) (abs_nonneg _) (by decide)
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,
          Real.sq_sqrt (Nat.cast_nonneg d),mul_div_cancel₀ _ hd_pos.ne'] at hlt
        exact hlt
      nlinarith [norm_nonneg ((billiardIter Ω q w_star).1 - w_star.1),mul_pos hc_w hbL_pos,hdisp]
    obtain ⟨i,hi⟩ := hex
    refine ⟨i,le_trans ?_ ((div_le_div_iff_of_pos_right (by linarith only [hM_bd])).mpr hi)⟩
    have hrew : c_w * b_L / Real.sqrt d / M_bd = (Real.sqrt d * M_bd / c_w)⁻¹ * b_L := by
      field_simp [hc_w.ne',show M_bd ≠ 0 by linarith,show Real.sqrt d ≠ 0 by positivity]
    rw [hrew]
    have hlog : Real.exp (-(max 0 (Real.log (Real.sqrt d * M_bd / c_w)))) ≤ (Real.sqrt d * M_bd / c_w)⁻¹ :=
      hexp_le_of_log (by positivity) le_rfl
    calc Real.exp (-H₀)
        ≤ Real.exp (-(max 0 (Real.log (Real.sqrt d * M_bd / c_w))) + (-K₀ * (L : ℝ))) := by
          apply Real.exp_le_exp.mpr; dsimp only [H₀,C_H0]
          have h1 : max 0 (Real.log (Real.sqrt d * M_bd / c_w)) ≤
              max 0 (Real.log (Real.sqrt d * M_bd / c_w)) * (L : ℝ) :=
            le_mul_of_one_le_right (le_max_left _ _) hL_ge1
          nlinarith only [h1,hL_ge1]
      _ = Real.exp (-(max 0 (Real.log (Real.sqrt d * M_bd / c_w)))) * b_L := Real.exp_add _ _
      _ ≤ (Real.sqrt d * M_bd / c_w)⁻¹ * b_L := mul_le_mul_of_nonneg_right hlog hbL_pos.le
  -- Propagate coordinate lower bound along `reachNet S w_star r_sep k`!
  have hprop : ∀ k : ℕ, ∀ s ∈ reachNet S w_star r_sep k,
      ∃ w_s ∈ Cap Ω b_L, dist w_s s < ϱ_L / 16 ∧
        ∃ i : Fin d, Real.exp (-(Λ ^ k * H₀)) ≤ |((billiardIter Ω q w_s).1 - w_s.1) i| / M_bd := by
    intro k
    induction k with
    | zero =>
      intro s hs
      rw [reachNet,Finset.mem_singleton] at hs; rw [hs]
      obtain ⟨i,hi⟩ := hw_coord
      exact ⟨w_star,hw_cap,by rw [dist_self]; positivity,i,by simpa using hi⟩
    | succ k ih =>
      intro s hs
      rcases Finset.mem_union.mp hs with hs_old | hs_new
      · obtain ⟨w_s,hw_c,hw_d,i,hi⟩ := ih s hs_old
        refine ⟨w_s,hw_c,hw_d,i,le_trans ?_ hi⟩
        apply Real.exp_le_exp.mpr
        have hpow : Λ ^ k ≤ Λ ^ (k + 1) := by
          rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) k) (by linarith)
        nlinarith only [hpow,hH₀_ge1]
      · obtain ⟨hsS,s',hs'R,hdss'⟩ := Finset.mem_filter.mp hs_new
        obtain ⟨w',hw'_cap,hw'_dist,i,hi⟩ := ih s' hs'R
        have hs'_cap := hS_cap s' (reachNet_subset hwS r_sep k hs'R)
        obtain ⟨a,ha⟩ := hatlas s' hs'_cap.1 hs'_cap.2.1
        have hw'_pa : dist w' (p_a a) < δ_ch / 32 := by
          calc dist w' (p_a a) ≤ dist w' s' + dist s' (p_a a) := dist_triangle _ _ _
            _ < ϱ_L / 16 + δ_ch / 64 := add_lt_add hw'_dist ha
            _ ≤ δ_ch / 32 := by linarith only [hϱ_δ128,hδ_ch]
        have hs_pa : dist s (p_a a) < δ_ch / 32 := by
          calc dist s (p_a a) ≤ dist s s' + dist s' (p_a a) := dist_triangle _ _ _
            _ < 2 * r_sep + δ_ch / 64 := add_lt_add hdss' ha
            _ ≤ δ_ch / 32 := by dsimp only [r_sep]; linarith only [hϱ_δ128,hδ_ch]
        obtain ⟨x',hx'_2,hx'_eq⟩ := (ch a).surj w' hw'_cap.1 hw'_cap.2.1 (by linarith only [hw'_pa,hδ_ch])
        obtain ⟨x,hx_2,hx_eq⟩ := (ch a).surj s (hS_cap s hsS).1 (hS_cap s hsS).2.1 (by linarith only [hs_pa,hδ_ch])
        have hx'_16 : x' ∈ ball (0 : V m) (δ_ch / 16) := by
          rw [mem_ball,dist_eq_norm,sub_zero]
          have hlo := (ch a).lip_lo x' (ball_subset_ball (by linarith only [hδ_ch]) hx'_2) 0 (mem_ball_self hδ_ch)
          rw [hx'_eq,(ch a).map_zero,sub_zero] at hlo; linarith only [hlo,hw'_pa]
        have hx_16 : x ∈ ball (0 : V m) (δ_ch / 16) := by
          rw [mem_ball,dist_eq_norm,sub_zero]
          have hlo := (ch a).lip_lo x (ball_subset_ball (by linarith only [hδ_ch]) hx_2) 0 (mem_ball_self hδ_ch)
          rw [hx_eq,(ch a).map_zero,sub_zero] at hlo; linarith only [hlo,hs_pa]
        have hxx' : ‖x - x'‖ < ϱ_L / 4 := by
          have hlo := (ch a).lip_lo x (ball_subset_ball (by linarith only [hδ_ch]) hx_2)
            x' (ball_subset_ball (by linarith only [hδ_ch]) hx'_2)
          rw [hx_eq,hx'_eq] at hlo
          have hdsw : dist s w' < ϱ_L / 8 := by
            calc dist s w' ≤ dist s s' + dist s' w' := dist_triangle _ _ _
              _ < 2 * r_sep + ϱ_L / 16 := add_lt_add hdss' (by rw [dist_comm]; exact hw'_dist)
              _ = ϱ_L / 8 := by dsimp only [r_sep]; ring
          linarith only [hlo,hdsw]
        have hHk_ge1 : 1 ≤ Λ ^ k * H₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hH₀_ge1
        have hlint := (chart_coord_log_lintegral hΩ hconv hana cd hδ_ch hM_bd hext (ch a) hL1 hqL
          hϱ_pos (by linarith only [hϱ_δ128,hδ_ch]) hϱ_cd hϱ_ext hϱ_inc hHk_ge1 hx'_16
          (by rw [hx'_eq]; exact hw'_cap) i (by rw [hx'_eq]; exact hi)).2
        obtain ⟨x₁,hx₁_sub⟩ := hsubball (ch a) hbL_pos hbL_le4 hx_16 (by rw [hx_eq]; exact hS_cap s hsS)
          (r := ϱ_L / 32) (by positivity) (le_min (by linarith only [hϱ_δ128,hδ_ch]) (by linarith only [hϱ_rcap,hϱ_pos]))
        have hB1_sub : ball x₁ (c_sub * (ϱ_L / 32)) ⊆ ball x' ϱ_L := fun y hy => by
          have hyx : ‖y - x‖ < ϱ_L / 32 := by simpa [mem_ball,dist_eq_norm] using (hx₁_sub hy).1
          rw [mem_ball,dist_eq_norm]
          calc ‖y - x'‖ ≤ ‖y - x‖ + ‖x - x'‖ := by simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - x')
            _ < ϱ_L / 32 + ϱ_L / 4 := add_lt_add hyx hxx'
            _ < ϱ_L := by linarith only [hϱ_pos]
        obtain ⟨y₁,hy₁_in,hy₁_val⟩ := subball_witness_of_log_lintegral hm_pos hϱ_pos (by positivity) hHk_ge1 hB1_sub hlint
        have hratio : ϱ_L / (c_sub * (ϱ_L / 32)) = 32 / c_sub := by
          field_simp [hϱ_pos.ne',hc_sub.ne']
        rw [hratio] at hy₁_val
        have hy₁_in2 : y₁ ∈ ball x' (2 * ϱ_L) := ball_subset_ball (by linarith only [hϱ_pos]) (hB1_sub hy₁_in)
        dsimp only [chartDispCoord] at hy₁_val
        rw [indicator_of_mem hy₁_in2,abs_div,hMabs] at hy₁_val
        have hy₁_x : ‖y₁ - x‖ < ϱ_L / 32 := by simpa [mem_ball,dist_eq_norm] using (hx₁_sub hy₁_in).1
        have hdist_y1 : dist ((ch a).Ψ y₁) s < ϱ_L / 16 := by
          have hy₁_ch : y₁ ∈ ball (0 : V m) δ_ch := by
            rw [mem_ball,dist_eq_norm,sub_zero]
            have hxn : ‖x‖ < δ_ch / 16 := by simpa [mem_ball,dist_eq_norm] using hx_16
            calc ‖y₁‖ ≤ ‖y₁ - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y₁ - x) x
              _ < ϱ_L / 32 + δ_ch / 16 := add_lt_add hy₁_x hxn
              _ ≤ δ_ch := by linarith only [hϱ_δ128,hδ_ch]
          have hhi := (ch a).lip_hi y₁ hy₁_ch x (ball_subset_ball (by linarith only [hδ_ch]) hx_2)
          rw [hx_eq] at hhi; linarith only [hhi,hy₁_x]
        refine ⟨(ch a).Ψ y₁,(hx₁_sub hy₁_in).2,hdist_y1,i,?_⟩
        have hpow : (1540 * (m : ℝ) * (32 / c_sub) ^ m + 2) * (Λ ^ k * H₀) = Λ ^ (k + 1) * H₀ := by
          dsimp only [Λ]; rw [pow_succ']; ring
        rwa [hpow] at hy₁_val
  -- Every `s ∈ S` is reached at `k = S.card`!
  have hreach_all : reachNet S w_star r_sep S.card = S :=
    reachNet_complete hΩ hconv hbL_pos hbL_lt1 hr_sep_pos hwS hS_cap hS_cov
  let H_fin : ℝ := Λ ^ S.card * H₀
  have hH_fin_ge1 : 1 ≤ H_fin := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hH₀_ge1
  -- For each `s ∈ S`, bound the Liouville measure of the local sublevel suspension around `s`
  have hcover_piece : ∀ s ∈ S,
      ∃ (a : Fin M_at) (x_s : V m) (i : Fin d),
        (∀ z : State d, (∃ w ∈ Cap Ω b_L, dist w s < r_sep ∧ ∃ τ ∈ Ioo (0 : ℝ) D,
          z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧ ‖(billiardIter Ω q w).1 - w.1‖ ≤ η) →
          z ∈ chartSusp (ch a) D {y ∈ ball x_s ϱ_L | |chartDispCoord (ch a) q i M_bd x_s ϱ_L y| ≤ η / M_bd}) ∧
        liouville Ω (chartSusp (ch a) D
          {y ∈ ball x_s ϱ_L | |chartDispCoord (ch a) q i M_bd x_s ϱ_L y| ≤ η / M_bd}) ≤
          ENNReal.ofReal (C_susp * H_fin / Real.log (M_bd / η)) := by
    intro s hsS
    have hsR : s ∈ reachNet S w_star r_sep S.card := hreach_all.symm ▸ hsS
    obtain ⟨w_s,hws_cap,hws_dist,i,hi⟩ := hprop S.card s hsR
    obtain ⟨a,ha⟩ := hatlas s (hS_cap s hsS).1 (hS_cap s hsS).2.1
    have hws_pa : dist w_s (p_a a) < δ_ch / 32 := by
      calc dist w_s (p_a a) ≤ dist w_s s + dist s (p_a a) := dist_triangle _ _ _
        _ < ϱ_L / 16 + δ_ch / 64 := add_lt_add hws_dist ha
        _ ≤ δ_ch / 32 := by linarith only [hϱ_δ128,hδ_ch]
    obtain ⟨x_s,hxs_2,hxs_eq⟩ := (ch a).surj w_s hws_cap.1 hws_cap.2.1 (by linarith only [hws_pa,hδ_ch])
    have hxs_16 : x_s ∈ ball (0 : V m) (δ_ch / 16) := by
      rw [mem_ball,dist_eq_norm,sub_zero]
      have hlo := (ch a).lip_lo x_s (ball_subset_ball (by linarith only [hδ_ch]) hxs_2) 0 (mem_ball_self hδ_ch)
      rw [hxs_eq,(ch a).map_zero,sub_zero] at hlo; linarith only [hlo,hws_pa]
    refine ⟨a,x_s,i,?_,?_⟩
    · rintro z ⟨w,hw_cap,hws,τ,hτ,hz1,hz2,hdisp⟩
      have hw_pa : dist w (p_a a) < δ_ch / 32 := by
        calc dist w (p_a a) ≤ dist w s + dist s (p_a a) := dist_triangle _ _ _
          _ < r_sep + δ_ch / 64 := add_lt_add hws ha
          _ ≤ δ_ch / 32 := by dsimp only [r_sep]; linarith only [hϱ_δ128,hδ_ch]
      obtain ⟨y,hy_2,hy_eq⟩ := (ch a).surj w hw_cap.1 hw_cap.2.1 (by linarith only [hw_pa,hδ_ch])
      have hy_ball : y ∈ ball x_s ϱ_L := by
        rw [mem_ball,dist_eq_norm]
        have hlo := (ch a).lip_lo y (ball_subset_ball (by linarith only [hδ_ch]) hy_2)
          x_s (ball_subset_ball (by linarith only [hδ_ch]) hxs_2)
        rw [hy_eq,hxs_eq] at hlo
        have hdw : dist w w_s < ϱ_L / 8 := by
          calc dist w w_s ≤ dist w s + dist s w_s := dist_triangle _ _ _
            _ < r_sep + ϱ_L / 16 := add_lt_add hws (by rw [dist_comm]; exact hws_dist)
            _ < ϱ_L / 8 := by dsimp only [r_sep]; linarith only [hϱ_pos]
        linarith only [hlo,hdw,hϱ_pos]
      have hy_ball2 : y ∈ ball x_s (2 * ϱ_L) := ball_subset_ball (by linarith only [hϱ_pos]) hy_ball
      have hval_le : |chartDispCoord (ch a) q i M_bd x_s ϱ_L y| ≤ η / M_bd := by
        dsimp only [chartDispCoord]
        rw [indicator_of_mem hy_ball2,hy_eq,abs_div,hMabs]
        have hcoord : |((billiardIter Ω q w).1 - w.1) i| ≤ ‖(billiardIter Ω q w).1 - w.1‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((billiardIter Ω q w).1 - w.1) i
        exact (div_le_div_iff_of_pos_right (by linarith only [hM_bd])).mpr (hcoord.trans hdisp)
      exact ⟨y,⟨⟨hy_ball,hval_le⟩,ball_subset_ball (by linarith only [hδ_ch]) hy_2⟩,τ,hτ,by rw [hy_eq]; exact hz1,by rw [hy_eq]; exact hz2⟩
    · obtain ⟨hg_meas,hlint⟩ := chart_coord_log_lintegral hΩ hconv hana cd hδ_ch hM_bd hext (ch a) hL1 hqL
        hϱ_pos (by linarith only [hϱ_δ128,hδ_ch]) hϱ_cd hϱ_ext hϱ_inc hH_fin_ge1 hxs_16
        (by rw [hxs_eq]; exact hws_cap) i (by rw [hxs_eq]; exact hi)
      have hmark := markov_sublevel_of_log_lintegral hH_fin_ge1 hη hηM hg_meas hlint
      have hsusp := liouville_chartSusp_le hΩ (ch a) hD
        {y ∈ ball x_s ϱ_L | |chartDispCoord (ch a) q i M_bd x_s ϱ_L y| ≤ η / M_bd}
      have hdim : Module.finrank ℝ (V m) = m := finrank_euclideanSpace_fin
      have hvol_le : volume (ball x_s ϱ_L) ≤ ENNReal.ofReal (V₁ + 1) := by
        rw [Measure.addHaar_ball volume x_s hϱ_pos.le,hdim]
        have hϱ_le1 : ϱ_L ^ m ≤ 1 := pow_le_one₀ hϱ_pos.le (by linarith only [hϱ_δ128,hδ_ch1])
        have hfin : volume (ball (0 : V m) 1) ≠ ⊤ := measure_ball_lt_top.ne
        calc ENNReal.ofReal (ϱ_L ^ m) * volume (ball (0 : V m) 1)
            ≤ 1 * volume (ball (0 : V m) 1) := mul_le_mul_left (ENNReal.ofReal_le_one.mpr hϱ_le1) _
          _ = ENNReal.ofReal V₁ := by rw [one_mul,ENNReal.ofReal_toReal hfin]
          _ ≤ ENNReal.ofReal (V₁ + 1) := ENNReal.ofReal_le_ofReal (by linarith)
      have hlog_pos : 0 < Real.log (M_bd / η) := Real.log_pos ((one_lt_div hη).mpr hηM)
      refine hsusp.trans ?_
      refine (mul_le_mul_right (hmark.trans (mul_le_mul_right hvol_le _)) _).trans ?_
      rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hrearr : (d : ℝ) * K_Φ ^ (d + (d - 1)) * D * (1540 * (m : ℝ) * H_fin / Real.log (M_bd / η)) * (V₁ + 1) =
          ((d : ℝ) * K_Φ ^ (d + (d - 1)) * D * (1540 * (m : ℝ)) * (V₁ + 1)) * (H_fin / Real.log (M_bd / η)) := by ring
      have hle_cs : (d : ℝ) * K_Φ ^ (d + (d - 1)) * D * (1540 * (m : ℝ)) * (V₁ + 1) ≤ C_susp := by
        change (d : ℝ) * K_Φ ^ (d + (d - 1)) * D * (1540 * (m : ℝ)) * (V₁ + 1) ≤
          (d : ℝ) * K_Φ ^ (d + (d - 1)) * D * (1540 * (m : ℝ)) * (V₁ + 1) + 1
        linarith
      change (d : ℝ) * K_Φ ^ (d + (d - 1)) * D * (1540 * (m : ℝ) * H_fin / Real.log (M_bd / η)) * (V₁ + 1) ≤
        C_susp * H_fin / Real.log (M_bd / η)
      rw [hrearr,mul_div_assoc C_susp H_fin]
      have hH_nn : 0 ≤ H_fin := by linarith only [hH_fin_ge1]
      exact mul_le_mul_of_nonneg_right hle_cs (div_nonneg hH_nn hlog_pos.le)
  -- Sum over all `s ∈ S` and bound `S.card * C_susp * H_fin` by `C_cap * exp(exp(C_cap * L^κ))`
  choose af xsf if_ hsub_s hmeas_s using fun s : S => hcover_piece s.1 s.2
  have htot_sub : {z : State d | ∃ w ∈ Cap Ω b_L, ∃ τ ∈ Ioo (0 : ℝ) D,
        z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧ ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} ⊆
      ⋃ s : S, chartSusp (ch (af s)) D
        {y ∈ ball (xsf s) ϱ_L | |chartDispCoord (ch (af s)) q (if_ s) M_bd (xsf s) ϱ_L y| ≤ η / M_bd} := by
    rintro z ⟨w,hw_cap,τ,hτ,hz1,hz2,hdisp⟩
    obtain ⟨s,hsS,hws⟩ := hS_cov w hw_cap
    exact mem_iUnion.mpr ⟨⟨s,hsS⟩,hsub_s ⟨s,hsS⟩ z ⟨w,hw_cap,hws,τ,hτ,hz1,hz2,hdisp⟩⟩
  have hlog_pos : 0 < Real.log (M_bd / η) := Real.log_pos ((one_lt_div hη).mpr hηM)
  have hsum_le : liouville Ω {z : State d | ∃ w ∈ Cap Ω b_L, ∃ τ ∈ Ioo (0 : ℝ) D,
        z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧ ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} ≤
      ENNReal.ofReal ((S.card : ℝ) * (C_susp * H_fin / Real.log (M_bd / η))) := by
    refine (measure_mono htot_sub).trans ?_
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun s _ => hmeas_s s).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine hsum_le.trans ?_
  rw [← mul_div_assoc,← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ hlog_pos.le
  -- Bound `(S.card : ℝ) * C_susp * (Λ ^ S.card * H₀) ≤ C_cap * exp(exp(C_cap * L^κ))`
  have hScard_exp : (S.card : ℝ) ≤ Real.exp (C_pack * (L : ℝ) ^ kappa Ω) := by
    have hr2 : (R_tot + 1) / (r_sep / 2) = 64 * (R_tot + 1) * Real.exp (C_rad * (L : ℝ) ^ kappa Ω) := by
      dsimp only [r_sep]; rw [hϱ_eq,Real.exp_neg]; field_simp [(Real.exp_pos _).ne']; ring
    have h64 : 64 * (R_tot + 1) ≤ Real.exp (max 0 (Real.log (64 * (R_tot + 1)))) := by
      calc 64 * (R_tot + 1) = Real.exp (Real.log (64 * (R_tot + 1))) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (max 0 (Real.log (64 * (R_tot + 1)))) := Real.exp_le_exp.mpr (le_max_right _ _)
    have hbase : (R_tot + 1) / (r_sep / 2) ≤
        Real.exp ((max 0 (Real.log (64 * (R_tot + 1))) + C_rad) * (L : ℝ) ^ kappa Ω) := by
      rw [hr2]
      calc 64 * (R_tot + 1) * Real.exp (C_rad * (L : ℝ) ^ kappa Ω)
          ≤ Real.exp (max 0 (Real.log (64 * (R_tot + 1)))) * Real.exp (C_rad * (L : ℝ) ^ kappa Ω) :=
            mul_le_mul_of_nonneg_right h64 (Real.exp_pos _).le
        _ = Real.exp (max 0 (Real.log (64 * (R_tot + 1))) + C_rad * (L : ℝ) ^ kappa Ω) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((max 0 (Real.log (64 * (R_tot + 1))) + C_rad) * (L : ℝ) ^ kappa Ω) := by
            apply Real.exp_le_exp.mpr
            have h1 := le_mul_of_one_le_right (le_max_left (0 : ℝ) (Real.log (64 * (R_tot + 1)))) hLkap_ge1
            linarith only [h1]
    calc (S.card : ℝ) ≤ ((R_tot + 1) / (r_sep / 2)) ^ (2 * d) := hS_card
      _ ≤ (Real.exp ((max 0 (Real.log (64 * (R_tot + 1))) + C_rad) * (L : ℝ) ^ kappa Ω)) ^ (2 * d) :=
          pow_le_pow_left₀ (by positivity) hbase (2 * d)
      _ = Real.exp (((2 * d : ℕ) : ℝ) * ((max 0 (Real.log (64 * (R_tot + 1))) + C_rad) * (L : ℝ) ^ kappa Ω)) := by
          rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (C_pack * (L : ℝ) ^ kappa Ω) := by
          apply Real.exp_le_exp.mpr
          have h1 : 2 * (d : ℝ) * (max 0 (Real.log (64 * (R_tot + 1))) + C_rad) ≤ C_pack :=
            le_trans (by linarith) (le_max_right 1 _)
          push_cast; nlinarith only [h1,hLkap_ge1]
  have hΛ_pow : Λ ^ S.card ≤ Real.exp (Real.exp ((C_pack + max 0 (Real.log Λ)) * (L : ℝ) ^ kappa Ω)) := by
    have hlogΛ_nn : 0 ≤ Real.log Λ := Real.log_nonneg (by linarith only [hΛ_ge2])
    have h1 : Λ ^ S.card = Real.exp ((S.card : ℝ) * Real.log Λ) := by
      rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by linarith only [hΛ_ge2]),mul_comm]
    rw [h1]
    apply Real.exp_le_exp.mpr
    have hlog_le : Real.log Λ ≤ Real.exp (max 0 (Real.log Λ) * (L : ℝ) ^ kappa Ω) := by
      calc Real.log Λ ≤ max 0 (Real.log Λ) := le_max_right _ _
        _ ≤ max 0 (Real.log Λ) * (L : ℝ) ^ kappa Ω := le_mul_of_one_le_right (le_max_left _ _) hLkap_ge1
        _ ≤ Real.exp (max 0 (Real.log Λ) * (L : ℝ) ^ kappa Ω) := by linarith [Real.add_one_le_exp (max 0 (Real.log Λ) * (L : ℝ) ^ kappa Ω)]
    calc (S.card : ℝ) * Real.log Λ
        ≤ Real.exp (C_pack * (L : ℝ) ^ kappa Ω) * Real.exp (max 0 (Real.log Λ) * (L : ℝ) ^ kappa Ω) :=
          mul_le_mul hScard_exp hlog_le hlogΛ_nn (Real.exp_pos _).le
      _ = Real.exp ((C_pack + max 0 (Real.log Λ)) * (L : ℝ) ^ kappa Ω) := by
          rw [← Real.exp_add]; congr 1; ring
  have hH0_le : H₀ ≤ Real.exp (C_H0 * (L : ℝ) ^ kappa Ω) := by
    calc H₀ = C_H0 * (L : ℝ) := rfl
      _ ≤ C_H0 * (L : ℝ) ^ kappa Ω := mul_le_mul_of_nonneg_left hLkap_geL (by linarith only [hC_H0_ge1])
      _ ≤ Real.exp (C_H0 * (L : ℝ) ^ kappa Ω) := by linarith [Real.add_one_le_exp (C_H0 * (L : ℝ) ^ kappa Ω)]
  have hCsusp_le : C_susp ≤ C_cap := by
    have : C_susp + C_pack + C_H0 + max 0 (Real.log Λ) + 10 ≤ C_cap := le_max_right _ _
    linarith only [this,hC_pack_ge1,hC_H0_ge1,le_max_left (0 : ℝ) (Real.log Λ)]
  -- Combine `S.card * H₀ * Λ^S.card ≤ exp(exp(C_cap * L^κ))`
  have hprod_le : (S.card : ℝ) * H_fin ≤ Real.exp (Real.exp (C_cap * (L : ℝ) ^ kappa Ω)) := by
    dsimp only [H_fin]
    have hmul : (S.card : ℝ) * (Λ ^ S.card * H₀) ≤
        Real.exp (C_pack * (L : ℝ) ^ kappa Ω) * Real.exp (C_H0 * (L : ℝ) ^ kappa Ω) *
          Real.exp (Real.exp ((C_pack + max 0 (Real.log Λ)) * (L : ℝ) ^ kappa Ω)) := by
      have h1 : (S.card : ℝ) * H₀ ≤ Real.exp (C_pack * (L : ℝ) ^ kappa Ω) * Real.exp (C_H0 * (L : ℝ) ^ kappa Ω) :=
        mul_le_mul hScard_exp hH0_le (by linarith only [hH₀_ge1]) (Real.exp_pos _).le
      have h2 := mul_le_mul h1 hΛ_pow (pow_nonneg (by linarith only [hΛ_ge2]) S.card) (by positivity)
      linarith only [h2]
    refine hmul.trans ?_
    rw [← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsum1 : C_pack * (L : ℝ) ^ kappa Ω + C_H0 * (L : ℝ) ^ kappa Ω ≤
        Real.exp ((C_pack + C_H0) * (L : ℝ) ^ kappa Ω) := by
      have heq : C_pack * (L : ℝ) ^ kappa Ω + C_H0 * (L : ℝ) ^ kappa Ω =
          (C_pack + C_H0) * (L : ℝ) ^ kappa Ω := by ring
      rw [heq]; linarith [Real.add_one_le_exp ((C_pack + C_H0) * (L : ℝ) ^ kappa Ω)]
    have hB : C_pack + C_H0 + max 0 (Real.log Λ) + 2 ≤ C_cap := by
      have : C_susp + C_pack + C_H0 + max 0 (Real.log Λ) + 10 ≤ C_cap := le_max_right _ _
      linarith only [this,hC_susp_ge1]
    have he1 : Real.exp ((C_pack + C_H0) * (L : ℝ) ^ kappa Ω) ≤
        Real.exp ((C_cap - 1) * (L : ℝ) ^ kappa Ω) :=
      Real.exp_le_exp.mpr (by nlinarith only [hB,hLkap_ge1,le_max_left (0 : ℝ) (Real.log Λ)])
    have he2 : Real.exp ((C_pack + max 0 (Real.log Λ)) * (L : ℝ) ^ kappa Ω) ≤
        Real.exp ((C_cap - 1) * (L : ℝ) ^ kappa Ω) :=
      Real.exp_le_exp.mpr (by nlinarith only [hB,hLkap_ge1,hC_H0_ge1])
    have htwo : 2 * Real.exp ((C_cap - 1) * (L : ℝ) ^ kappa Ω) ≤ Real.exp (C_cap * (L : ℝ) ^ kappa Ω) := by
      have h2e : (2 : ℝ) ≤ Real.exp ((L : ℝ) ^ kappa Ω) := by
        linarith [Real.add_one_le_exp ((L : ℝ) ^ kappa Ω),hLkap_ge1]
      calc 2 * Real.exp ((C_cap - 1) * (L : ℝ) ^ kappa Ω)
          ≤ Real.exp ((L : ℝ) ^ kappa Ω) * Real.exp ((C_cap - 1) * (L : ℝ) ^ kappa Ω) :=
            mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
        _ = Real.exp (C_cap * (L : ℝ) ^ kappa Ω) := by rw [← Real.exp_add]; congr 1; ring
    linarith only [hsum1,he1,he2,htwo]
  calc (S.card : ℝ) * C_susp * H_fin = C_susp * ((S.card : ℝ) * H_fin) := by ring
    _ ≤ C_cap * Real.exp (Real.exp (C_cap * (L : ℝ) ^ kappa Ω)) :=
        mul_le_mul hCsusp_le hprod_le (by positivity) (by linarith only [hC_cap_ge1])

/-- Main theorem of Section 15: unconditional analytic convex return-tube bounds (`AnalyticTubes Ω`). -/
theorem analytic_tubes {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) :
    AnalyticTubes Ω := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨RΩ,hRΩ⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
  let D : ℝ := max 1 (2 * RΩ) + 1
  have hD_pos : 0 < D := by dsimp only [D]; linarith [le_max_left (1 : ℝ) (2 * RΩ)]
  have hD_lt : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ < D := fun x hx y hy => by
    have hcl : closure Ω ⊆ closedBall (0 : V d) RΩ := closure_minimal hRΩ isClosed_closedBall
    have h1 : ‖x‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hx
    have h2 : ‖y‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hy
    exact (norm_sub_le x y).trans_lt (by dsimp only [D]; linarith [le_max_right (1 : ℝ) (2 * RΩ)])
  obtain ⟨K_col,hK_col_top,hcol_ev⟩ := Collar.collar_loss hΩ
  obtain ⟨a₀,ha₀,hcol_ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hcol_ev)
  obtain ⟨K₀,C_cap,M_bd,hK₀,hC_cap,hM_bd,hcap_bd⟩ := cap_sublevel_susp_bound hΩ hconv hana hD_pos
  let L₀ : ℕ := max 2 (Nat.ceil a₀⁻¹ + 1)
  let C : ℝ := max (8 * C_cap) (max (K_col.toReal * (2 + D) + 1)
    ((L₀ : ℝ) * (liouville Ω).real univ + 1))
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith only [hC_cap]) (le_max_left _ _)
  have h8C : 8 * C_cap ≤ C := le_max_left _ _
  have hCcap_leC : C_cap ≤ C := by linarith only [h8C,hC_cap]
  have hcol_C : K_col.toReal * (2 + D) ≤ C := by
    have := (le_max_left (K_col.toReal * (2 + D) + 1) ((L₀ : ℝ) * (liouville Ω).real univ + 1)).trans
      (le_max_right (8 * C_cap) _)
    linarith only [this]
  have hL0_C : (L₀ : ℝ) * (liouville Ω).real univ ≤ C := by
    have := (le_max_right (K_col.toReal * (2 + D) + 1) ((L₀ : ℝ) * (liouville Ω).real univ + 1)).trans
      (le_max_right (8 * C_cap) _)
    linarith only [this]
  -- Asymptotic smallness of `log t * t ^ (-1/8)` and `log t * t ^ (-1/4)`
  have hlog_18 : Tendsto (fun t : ℝ => Real.log t * t ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht.le,div_eq_mul_inv]
  have hlog_14 : Tendsto (fun t : ℝ => Real.log t * t ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht.le,div_eq_mul_inv]
  refine ⟨C,hC_pos,?_⟩
  filter_upwards [eventually_gt_atTop (2 : ℝ),
    hlog_14.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlog_18.eventually (gt_mem_nhds (show (0 : ℝ) < M_bd / (6 * (1 + D)) by positivity))]
    with t ht2 h14 h18
  have ht_pos : 0 < t := by linarith only [ht2]
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith only [ht2])
  intro L hL
  have hL2 : 2 ≤ L := hL.1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  by_cases hLbig : L₀ ≤ L
  · -- Main regime `L ≥ L₀`
    let a : ℝ := (L : ℝ)⁻¹
    have ha_pos : 0 < a := inv_pos.mpr hL_pos
    have ha_lt : a < a₀ := by
      have h1 : a₀⁻¹ < (L : ℝ) := by
        have h2 : Nat.ceil a₀⁻¹ + 1 ≤ L := le_trans (le_max_right 2 _) hLbig
        have h3 : a₀⁻¹ ≤ (Nat.ceil a₀⁻¹ : ℝ) := Nat.le_ceil _
        have h4 : ((Nat.ceil a₀⁻¹ + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2
        push_cast at h4; linarith only [h3,h4]
      have h2 := inv_strictAnti₀ (inv_pos.mpr ha₀) h1
      rwa [inv_inv] at h2
    have hcol := (hcol_ball (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos ha_pos]; exact ha_lt) ha_pos).2
      (-D) (L : ℝ)
    let E : Set (State d) := Collar.visits Ω (-D) (L : ℝ) a
    refine ⟨E,?_,fun q hq => ?_⟩
    · -- Collar loss bound `(liouville Ω).real E ≤ C / L`
      have h1 : liouville Ω E ≤ ENNReal.ofReal (K_col.toReal * (2 + D) / (L : ℝ)) := by
        refine hcol.2.trans ?_
        have hKeq : K_col = ENNReal.ofReal K_col.toReal := (ENNReal.ofReal_toReal hK_col_top).symm
        have hpos_int : 0 ≤ (L : ℝ) + a - -D := by linarith only [hL_pos,ha_pos,hD_pos]
        conv_lhs => rw [hKeq]
        rw [← ENNReal.ofReal_pow ha_pos.le,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg hpos_int)]
        apply ENNReal.ofReal_le_ofReal
        have hsum_le : ((L : ℝ) + a - -D) * a ^ 2 ≤ (2 + D) / (L : ℝ) := by
          dsimp only [a]
          have ha1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_ge1
          have hnum : (L : ℝ) + (L : ℝ)⁻¹ + D ≤ (2 + D) * (L : ℝ) := by nlinarith only [hL_ge1,ha1,hD_pos]
          have heq : ((L : ℝ) + (L : ℝ)⁻¹ - -D) * ((L : ℝ)⁻¹) ^ 2 =
              ((L : ℝ) + (L : ℝ)⁻¹ + D) / ((L : ℝ) ^ 2) := by field_simp [hL_pos.ne']; ring
          rw [heq,div_le_div_iff₀ (pow_pos hL_pos 2) hL_pos]
          nlinarith only [hnum,hL_pos]
        calc K_col.toReal * ((L : ℝ) + a - -D) * a ^ 2
            = K_col.toReal * (((L : ℝ) + a - -D) * a ^ 2) := by ring
          _ ≤ K_col.toReal * ((2 + D) / (L : ℝ)) := mul_le_mul_of_nonneg_left hsum_le ENNReal.toReal_nonneg
          _ = K_col.toReal * (2 + D) / (L : ℝ) := by ring
      rw [measureReal_def]
      have h2 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal (by positivity))
      exact h2.trans (div_le_div_of_nonneg_right hcol_C hL_pos.le)
    · -- Return tube bound for `q ∈ Icc 1 L`
      let ε : ℝ := t ^ (-(1 / 4 : ℝ))
      let η : ℝ := 3 * (1 + D) * (L : ℝ) * ε
      have hε_pos : 0 < ε := Real.rpow_pos_of_pos ht_pos _
      have hη_pos : 0 < η := by dsimp only [η]; positivity
      have hε_le : ε ≤ (2 * (L : ℝ))⁻¹ := by
        have hLε : (L : ℝ) * ε < 1 / 2 :=
          (mul_le_mul_of_nonneg_right hL.2 hε_pos.le).trans_lt h14
        rw [← one_div,le_div_iff₀ (by positivity)]
        linarith only [hLε]
      have hη_small : η ≤ (M_bd / 2) * t ^ (-(1 / 8 : ℝ)) := by
        have hpow : t ^ (-(1 / 4 : ℝ)) = t ^ (-(1 / 8 : ℝ)) * t ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_add ht_pos]; congr 1; norm_num
        have h1 : (L : ℝ) * t ^ (-(1 / 8 : ℝ)) < M_bd / (6 * (1 + D)) :=
          (mul_le_mul_of_nonneg_right hL.2 (Real.rpow_pos_of_pos ht_pos _).le).trans_lt h18
        have h2 : 3 * (1 + D) * ((L : ℝ) * t ^ (-(1 / 8 : ℝ))) ≤ M_bd / 2 := by
          have := mul_le_mul_of_nonneg_left h1.le (by positivity : 0 ≤ 3 * (1 + D))
          have hrhs : 3 * (1 + D) * (M_bd / (6 * (1 + D))) = M_bd / 2 := by
            field_simp [show (1 + D) ≠ 0 by linarith]; ring
          linarith only [this,hrhs]
        calc η = (3 * (1 + D) * ((L : ℝ) * t ^ (-(1 / 8 : ℝ)))) * t ^ (-(1 / 8 : ℝ)) := by
              dsimp only [η,ε]; rw [hpow]; ring
          _ ≤ (M_bd / 2) * t ^ (-(1 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos ht_pos _).le
      have ht18_le1 : t ^ (-(1 / 8 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [ht2]) (by norm_num)
      have hη_ltM : η < M_bd := by
        have h1 : (M_bd / 2) * t ^ (-(1 / 8 : ℝ)) ≤ M_bd / 2 :=
          mul_le_of_le_one_right (by linarith only [hM_bd]) ht18_le1
        linarith only [hη_small,h1,hM_bd]
      have hlog_ge : (1 / 8 : ℝ) * Real.log t ≤ Real.log (M_bd / η) := by
        have hdiv : t ^ (1 / 8 : ℝ) ≤ M_bd / η := by
          rw [le_div_iff₀ hη_pos]
          calc t ^ (1 / 8 : ℝ) * η ≤ t ^ (1 / 8 : ℝ) * ((M_bd / 2) * t ^ (-(1 / 8 : ℝ))) :=
                mul_le_mul_of_nonneg_left hη_small (Real.rpow_pos_of_pos ht_pos _).le
            _ = (M_bd / 2) * (t ^ (1 / 8 : ℝ) * t ^ (-(1 / 8 : ℝ))) := by ring
            _ = M_bd / 2 := by rw [← Real.rpow_add ht_pos,add_neg_cancel,Real.rpow_zero,mul_one]
            _ ≤ M_bd := by linarith only [hM_bd]
        calc (1 / 8 : ℝ) * Real.log t = Real.log (t ^ (1 / 8 : ℝ)) := (Real.log_rpow ht_pos _).symm
          _ ≤ Real.log (M_bd / η) := Real.log_le_log (Real.rpow_pos_of_pos ht_pos _) hdiv
      have hcap_mono : Real.exp (-K₀ * (L : ℝ)) ≤ (L : ℝ)⁻¹ := by
        have h1 : (L : ℝ) ≤ Real.exp (K₀ * (L : ℝ)) := by
          have : (L : ℝ) ≤ K₀ * (L : ℝ) := le_mul_of_one_le_left hL_pos.le hK₀
          linarith [Real.add_one_le_exp (K₀ * (L : ℝ))]
        rw [show -K₀ * (L : ℝ) = -(K₀ * (L : ℝ)) by ring,Real.exp_neg]
        exact inv_anti₀ hL_pos h1
      have hsub_cap : nearSection Ω L ε q \ E ⊆
          {z : State d | ∃ w ∈ Cap Ω (Real.exp (-K₀ * (L : ℝ))),
            ∃ τ ∈ Ioo (0 : ℝ) D, z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧
            ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} := fun z hz => by
        obtain ⟨w₀,hw₀_cap,τ₀,hτ₀,hz1,hz2,hdisp⟩ :=
          backward_projection_small_displacement hΩ hconv hD_pos hD_lt (by omega) hq.1 hq.2 hε_le hz
        exact ⟨w₀,⟨hw₀_cap.1,hw₀_cap.2.1,hcap_mono.trans hw₀_cap.2.2⟩,τ₀,hτ₀,hz1,hz2,hdisp⟩
      have hmeas_enn := (measure_mono hsub_cap).trans (hcap_bd L q hL2 hq.2 hq.1 hη_pos hη_ltM)
      rw [measureReal_def]
      have hlog_Mη_pos : 0 < Real.log (M_bd / η) := Real.log_pos ((one_lt_div hη_pos).mpr hη_ltM)
      have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_enn).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
      refine hreal.trans ?_
      have hexp_mono : Real.exp (Real.exp (C_cap * (L : ℝ) ^ kappa Ω)) ≤
          Real.exp (Real.exp (C * (L : ℝ) ^ kappa Ω)) :=
        Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCcap_leC (by positivity)))
      calc C_cap * Real.exp (Real.exp (C_cap * (L : ℝ) ^ kappa Ω)) / Real.log (M_bd / η)
          ≤ C_cap * Real.exp (Real.exp (C_cap * (L : ℝ) ^ kappa Ω)) / ((1 / 8 : ℝ) * Real.log t) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_ge
        _ = (8 * C_cap) * Real.exp (Real.exp (C_cap * (L : ℝ) ^ kappa Ω)) / Real.log t := by ring
        _ ≤ C * Real.exp (Real.exp (C * (L : ℝ) ^ kappa Ω)) / Real.log t := by
            apply div_le_div_of_nonneg_right _ hlogt_pos.le
            exact mul_le_mul h8C hexp_mono (Real.exp_pos _).le hC_pos.le
  · -- Small `L < L₀`: trivial exceptional set `Set.univ`
    have hLlt : (L : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast (le_of_not_ge hLbig)
    refine ⟨Set.univ,?_,fun _ _ => ?_⟩
    · rw [le_div_iff₀ hL_pos,mul_comm]
      exact (mul_le_mul_of_nonneg_right hLlt (measureReal_nonneg (μ := liouville Ω) (s := univ))).trans hL0_C
    · rw [sdiff_univ,measureReal_empty]; positivity

/-! ## Sharp linear-exponent analytic tubes (`AnalyticTubesSharp`) & convex algebraic tubes (`eq:alglog`) -/

/-- Sharp exponent-1 real-analytic convex return-tube bound (holds even with zero curvature,
yielding `|R t| ≤ C * t ^ (d - 1) * tripleLog t ^ (-1)` independently of `[PW]`). -/
def AnalyticTubesSharp {d : ℕ} (Ω : Set (V d)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ L ∈ admissibleTimes t,
    TubeBound Ω L (t ^ (-(1 / 4 : ℝ))) (C / L)
      (fun _ => C * Real.exp (Real.exp (C * (L : ℝ))) / Real.log t)

/-- Single-exponential convex algebraic return-tube bound (`eq:alglog`, `main.tex:3355-3388`),
yielding `|R t| ≤ C * t ^ (d - 1) / doubleLog t` independently of `[PW]`. -/
def ConvexAlgebraicTubes {d : ℕ} (Ω : Set (V d)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ L ∈ admissibleTimes t,
    TubeBound Ω L (t ^ (-(1 / 4 : ℝ))) (C / L)
      (fun _ => C * Real.exp (C * (L : ℝ)) / Real.log t)

/-- Pure complex-algebraic local additive Cartan–Jensen valency property on the cap of a convex
real-analytic algebraic domain (`main.tex §§15.5–15.6`, eq. `eq:additive`, lines 3248–3358):
bounded Bézout valency `≤ C^q` of complex 1D slices of `B^q - id` gives the additive
excess-logarithm integral bound (`H → H + C_val ^ q`) on each chart ball `ball x' ϱ`.
Pure geometric/complex-analytic interface: ZERO spectral content, ZERO `[PW]`, ZERO mention
of `Theorem C` or `doubleLog`. -/
def ConvexAlgebraicAdditiveValency {d : ℕ} (Ω : Set (V d)) : Prop :=
  ∀ (cd : ComplexBoundaryData d Ω) {δ_ch C_ch : ℝ}
    (_hδ_ch : 0 < δ_ch) {K₀ C_ext M_bd : ℝ} (_hM_bd : 1 ≤ M_bd),
    (∀ (L q : ℕ), 1 ≤ L → q ≤ L →
      ∀ {w₀ : V d × V d}, Inward Ω w₀ → Real.exp (-K₀ * (L : ℝ)) ≤ inc Ω w₀ →
      ∀ {U : Set ℂ} {y v : ℂ → CV d}, IsOpen U →
        DifferentiableOn ℂ y U → DifferentiableOn ℂ v U →
        (∀ z ∈ U, cd.rC (y z) = 0) →
        (∀ z ∈ U, ‖y z - r2c w₀.1‖ < Real.exp (-C_ext * (L : ℝ))) →
        (∀ z ∈ U, ‖v z - r2c w₀.2‖ < Real.exp (-C_ext * (L : ℝ))) →
        ∃ y_q v_q : ℂ → CV d,
          DifferentiableOn ℂ y_q U ∧ DifferentiableOn ℂ v_q U ∧
          (∀ z ∈ U, ‖y_q z - y z‖ ≤ M_bd ∧ ‖v_q z - v z‖ ≤ M_bd) ∧
          (∀ z ∈ U, ∀ w : V d × V d, Inward Ω w →
            y z = r2c w.1 → v z = r2c w.2 →
            y_q z = r2c (billiardIter Ω q w).1 ∧ v_q z = r2c (billiardIter Ω q w).2)) →
    ∃ C_val : ℝ, 2 ≤ C_val ∧
      ∀ {p₀ : V d × V d} (ch : BoundaryChart d Ω cd δ_ch C_ch p₀)
        {L q : ℕ}, 1 ≤ L → q ≤ L →
        ∀ {ϱ H : ℝ}, 0 < ϱ → ϱ ≤ δ_ch / 32 → 8 * ϱ < cd.δ_c →
        C_ch * ϱ < Real.exp (-C_ext * (L : ℝ)) →
        4 * (2 * Real.sqrt d * cd.M_c + 2) * ϱ ≤ Real.exp (-K₀ * (L : ℝ)) →
        1 ≤ H →
        ∀ {x' : V (2 * (d - 1))}, x' ∈ ball (0 : V (2 * (d - 1))) (δ_ch / 16) →
        ch.Ψ x' ∈ Cap Ω (Real.exp (-K₀ * (L : ℝ))) →
        ∀ (i : Fin d),
        Real.exp (-H) ≤ |((billiardIter Ω q (ch.Ψ x')).1 - (ch.Ψ x').1) i| / M_bd →
        Measurable (chartDispCoord ch q i M_bd x' ϱ) ∧
          ∫⁻ y in ball x' ϱ, (negLog (chartDispCoord ch q i M_bd x' ϱ y) - ENNReal.ofReal H) ∂volume ≤
            ENNReal.ofReal (C_val ^ q) * volume (ball x' ϱ)

private lemma chart_coord_log_lintegral_linear {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    (cd : ComplexBoundaryData d Ω) {δ_ch C_ch K₀ C_ext M_bd : ℝ}
    (hδ_ch : 0 < δ_ch) (hM_bd : 1 ≤ M_bd)
    (hext : ∀ (L q : ℕ), 1 ≤ L → q ≤ L →
      ∀ {w₀ : V d × V d}, Inward Ω w₀ → Real.exp (-K₀ * (L : ℝ)) ≤ inc Ω w₀ →
      ∀ {U : Set ℂ} {y v : ℂ → CV d}, IsOpen U →
        DifferentiableOn ℂ y U → DifferentiableOn ℂ v U →
        (∀ z ∈ U, cd.rC (y z) = 0) →
        (∀ z ∈ U, ‖y z - r2c w₀.1‖ < Real.exp (-C_ext * (L : ℝ))) →
        (∀ z ∈ U, ‖v z - r2c w₀.2‖ < Real.exp (-C_ext * (L : ℝ))) →
        ∃ y_q v_q : ℂ → CV d,
          DifferentiableOn ℂ y_q U ∧ DifferentiableOn ℂ v_q U ∧
          (∀ z ∈ U, ‖y_q z - y z‖ ≤ M_bd ∧ ‖v_q z - v z‖ ≤ M_bd) ∧
          (∀ z ∈ U, ∀ w : V d × V d, Inward Ω w →
            y z = r2c w.1 → v z = r2c w.2 →
            y_q z = r2c (billiardIter Ω q w).1 ∧ v_q z = r2c (billiardIter Ω q w).2))
    {p₀ : V d × V d} (ch : BoundaryChart d Ω cd δ_ch C_ch p₀)
    {L q : ℕ} (hL1 : 1 ≤ L) (hqL : q ≤ L)
    {ϱ H : ℝ} (hϱ_pos : 0 < ϱ) (hϱ_δ : ϱ ≤ δ_ch / 32) (hϱ_cd : 8 * ϱ < cd.δ_c)
    (hϱ_ext : C_ch * ϱ < Real.exp (-C_ext * (L : ℝ)))
    (hϱ_inc : 4 * (2 * Real.sqrt d * cd.M_c + 2) * ϱ ≤ Real.exp (-K₀ * (L : ℝ)))
    (hH : 1 ≤ H)
    {x' : V (2 * (d - 1))} (hx' : x' ∈ ball (0 : V (2 * (d - 1))) (δ_ch / 16))
    (hcap' : ch.Ψ x' ∈ Cap Ω (Real.exp (-K₀ * (L : ℝ))))
    (i : Fin d)
    (hval0 : Real.exp (-H) ≤ |((billiardIter Ω q (ch.Ψ x')).1 - (ch.Ψ x').1) i| / M_bd) :
    Measurable (chartDispCoord ch q i M_bd x' ϱ) ∧
      ∫⁻ y in ball x' ϱ, negLog (chartDispCoord ch q i M_bd x' ϱ y) ∂volume ≤
        ENNReal.ofReal (1540 * ((2 * (d - 1) : ℕ) : ℝ) * H) * volume (ball x' ϱ) := by
  have hd : 2 ≤ d := hΩ.1
  have hm1 : 1 ≤ 2 * (d - 1) := by omega
  have hbL_pos : 0 < Real.exp (-K₀ * (L : ℝ)) := Real.exp_pos _
  have h2ball_sub : ball x' (2 * ϱ) ⊆ ball (0 : V (2 * (d - 1))) δ_ch := fun y hy => by
    rw [mem_ball, dist_eq_norm, sub_zero]
    have hx'n : ‖x'‖ < δ_ch / 16 := by simpa [mem_ball, dist_eq_norm] using hx'
    have hyn : ‖y - x'‖ < 2 * ϱ := by simpa [mem_ball, dist_eq_norm] using hy
    calc ‖y‖ ≤ ‖y - x'‖ + ‖x'‖ := by simpa [sub_add_cancel] using norm_add_le (y - x') x'
      _ < 2 * ϱ + δ_ch / 16 := add_lt_add hyn hx'n
      _ ≤ δ_ch := by linarith only [hϱ_δ, hδ_ch]
  have h2ball_inw : ∀ y ∈ ball x' (2 * ϱ), Inward Ω (ch.Ψ y) := fun y hy => by
    have hbd := ch.mem_bdry y (h2ball_sub hy)
    have hlip := chart_inc_lip hΩ cd ch h2ball_sub (by linarith only [hϱ_cd]) hy (mem_ball_self (by positivity))
    have hdx : ‖y - x'‖ < 2 * ϱ := by simpa [mem_ball, dist_eq_norm] using hy
    have hinc_ge : Real.exp (-K₀ * (L : ℝ)) / 2 < inc Ω (ch.Ψ y) := by
      have h1 := (abs_le.mp hlip).1
      have hL_pos : 0 < 2 * Real.sqrt d * cd.M_c + 2 := by have := cd.hM_c; positivity
      have h2 : (2 * Real.sqrt d * cd.M_c + 2) * ‖y - x'‖ < (2 * Real.sqrt d * cd.M_c + 2) * (2 * ϱ) :=
        mul_lt_mul_of_pos_left hdx hL_pos
      linarith only [h1, h2, hϱ_inc, hcap'.2.2, hbL_pos]
    refine ⟨hbd.1, hbd.2, ?_⟩
    unfold inc at hinc_ge; linarith only [hinc_ge, hbL_pos]
  have hΨ_cont : ContinuousOn ch.Ψ (ball x' (2 * ϱ)) := fun y hy => by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    exact ⟨ε / 2, by positivity, fun z hz hdz => by
      have h1 := ch.lip_hi z (h2ball_sub hz) y (h2ball_sub hy)
      rw [dist_eq_norm] at hdz; linarith only [h1, hdz]⟩
  have hdisp_cont : ContinuousOn (fun y => ((billiardIter Ω q (ch.Ψ y)).1 - (ch.Ψ y).1) i / M_bd)
      (ball x' (2 * ϱ)) := by
    have hiter : ContinuousOn (fun y => billiardIter Ω q (ch.Ψ y)) (ball x' (2 * ϱ)) :=
      (billiardIter_continuousOn_inward hΩ hconv hana cd q).comp hΨ_cont h2ball_inw
    have hsub : ContinuousOn (fun y => (billiardIter Ω q (ch.Ψ y)).1 - (ch.Ψ y).1) (ball x' (2 * ϱ)) :=
      (continuous_fst.comp_continuousOn hiter).sub (continuous_fst.comp_continuousOn hΨ_cont)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hsub).div_const M_bd
  have hg_meas : Measurable (chartDispCoord ch q i M_bd x' ϱ) :=
    measurable_indicator_of_continuousOn_open isOpen_ball hdisp_cont
  have hMabs : |M_bd| = M_bd := abs_of_pos (by linarith only [hM_bd])
  have hg0 : Real.exp (-H) ≤ |chartDispCoord ch q i M_bd x' ϱ x'| := by
    dsimp only [chartDispCoord]
    rw [indicator_of_mem (mem_ball_self (by positivity)), abs_div, hMabs]
    exact hval0
  have hg_ext : ∀ u : V (2 * (d - 1)), ‖u‖ = 1 →
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 6) ∧
        (∀ z ∈ ball (0 : ℂ) 6, ‖f z‖ ≤ 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, f t = (chartDispCoord ch q i M_bd x' ϱ (x' + (ϱ * t) • u) : ℂ)) := by
    intro u hu1
    have hx'2 : x' ∈ ball (0 : V (2 * (d - 1))) (δ_ch / 2) :=
      ball_subset_ball (by linarith only [hδ_ch]) hx'
    obtain ⟨y_hol, u_hol, hy_hol, hu_hol, hr0, hdev, hreal⟩ :=
      ch.lift x' u hx'2 hu1 ϱ hϱ_pos (by linarith only [hϱ_δ, hδ_ch])
    have hw'_inw : Inward Ω (ch.Ψ x') := h2ball_inw x' (mem_ball_self (by positivity))
    obtain ⟨y_q, _, hyq_hol, _, hbd_q, hreal_q⟩ :=
      hext L q hL1 hqL hw'_inw hcap'.2.2 isOpen_ball hy_hol hu_hol hr0
        (fun z hz => (hdev z hz).1.trans_lt hϱ_ext)
        (fun z hz => (hdev z hz).2.trans_lt hϱ_ext)
    refine ⟨fun z => ((y_q z - y_hol z) i) / (M_bd : ℂ), ?_, ?_, ?_⟩
    · have hd1 : DifferentiableOn ℂ (fun z => (y_q z - y_hol z) i) (ball 0 6) :=
        (differentiableOn_cv_iff.mp (hyq_hol.sub hy_hol)) i
      exact hd1.div_const (M_bd : ℂ)
    · intro z hz
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hM_bd])]
      rw [div_le_one (by linarith only [hM_bd])]
      exact (norm_le_pi_norm (y_q z - y_hol z) i).trans (hbd_q z hz).1
    · intro t ht
      have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) 6 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; linarith only [ht.2]
      have hyt_in : x' + (ϱ * t) • u ∈ ball x' (2 * ϱ) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hϱ_pos.le ht.1), hu1, mul_one]
        nlinarith only [hϱ_pos, ht.2]
      have hw_inw : Inward Ω (ch.Ψ (x' + (ϱ * t) • u)) := h2ball_inw _ hyt_in
      obtain ⟨hry, hru⟩ := hreal t ht
      obtain ⟨hyq_eq, _⟩ := hreal_q (t : ℂ) ht_ball (ch.Ψ (x' + (ϱ * t) • u)) hw_inw hry hru
      dsimp only [chartDispCoord]
      rw [indicator_of_mem hyt_in, Complex.ofReal_div]
      congr 1
      rw [hyq_eq, hry]
      simp [r2c, Pi.sub_apply]
  exact ⟨hg_meas, analytic_ball_log_lintegral hm1 hϱ_pos hH hg_meas hg0 hg_ext⟩

/-- Extract a point in any sub-ball `B₁ = ball x₁ r₁ ⊆ ball x' ϱ` with ADDITIVE step `H → H + Δ`! -/
private lemma subball_witness_of_additive_log {m : ℕ} (hm : 1 ≤ m) {x' x₁ : V m} {ϱ r₁ H Val : ℝ}
    (hϱ : 0 < ϱ) (hr₁ : 0 < r₁) (hH : 0 ≤ H) (hVal : 0 ≤ Val) (hsub : ball x₁ r₁ ⊆ ball x' ϱ)
    {g : V m → ℝ}
    (hlint : ∫⁻ y in ball x' ϱ, (negLog (g y) - ENNReal.ofReal H) ∂volume ≤
      ENNReal.ofReal Val * volume (ball x' ϱ)) :
    ∃ y₁ ∈ ball x₁ r₁,
      Real.exp (-(H + ((ϱ / r₁) ^ m * Val + 1))) ≤ |g y₁| := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (V m) := inferInstance
  let Δ : ℝ := (ϱ / r₁) ^ m * Val + 1
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  by_contra hall
  push Not at hall
  have hge : ∀ y ∈ ball x₁ r₁, ENNReal.ofReal Δ ≤ negLog (g y) - ENNReal.ofReal H := fun y hy => by
    have hlt := hall y hy
    unfold negLog
    by_cases h0 : g y = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hlog : Real.log |g y| < -(H + Δ) := by
        rw [Real.log_lt_iff_lt_exp (abs_pos.mpr h0)]; exact hlt
      have hinv : H + Δ ≤ Real.log |g y|⁻¹ := by rw [Real.log_inv]; linarith only [hlog]
      rw [← ENNReal.ofReal_sub _ hH]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hinv])
  have hdim : Module.finrank ℝ (V m) = m := finrank_euclideanSpace_fin
  have hvol_eq : volume (ball x' ϱ) = ENNReal.ofReal ((ϱ / r₁) ^ m) * volume (ball x₁ r₁) := by
    rw [Measure.addHaar_ball volume x' hϱ.le, Measure.addHaar_ball volume x₁ hr₁.le, hdim,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero m hr₁.ne')]
  have hlow : ENNReal.ofReal Δ * volume (ball x₁ r₁) ≤
      ENNReal.ofReal ((ϱ / r₁) ^ m * Val) * volume (ball x₁ r₁) := by
    calc ENNReal.ofReal Δ * volume (ball x₁ r₁)
        = ∫⁻ _y in ball x₁ r₁, ENNReal.ofReal Δ ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in ball x₁ r₁, (negLog (g y) - ENNReal.ofReal H) ∂volume :=
          setLIntegral_mono' measurableSet_ball hge
      _ ≤ ∫⁻ y in ball x' ϱ, (negLog (g y) - ENNReal.ofReal H) ∂volume := lintegral_mono_set hsub
      _ ≤ ENNReal.ofReal Val * volume (ball x' ϱ) := hlint
      _ = ENNReal.ofReal Val * (ENNReal.ofReal ((ϱ / r₁) ^ m) * volume (ball x₁ r₁)) := by rw [hvol_eq]
      _ = ENNReal.ofReal ((ϱ / r₁) ^ m * Val) * volume (ball x₁ r₁) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  have hV_ne0 : volume (ball x₁ r₁) ≠ 0 := (isOpen_ball.measure_pos volume (nonempty_ball.mpr hr₁)).ne'
  have hV_ne_top : volume (ball x₁ r₁) ≠ ⊤ := measure_ball_lt_top.ne
  have hcancel := (ENNReal.mul_le_mul_iff_left hV_ne0 hV_ne_top).mp hlow
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
  dsimp only [Δ] at hreal; linarith only [hreal]

/-- Markov sublevel measure bound from an additive excess-logarithm integral bound. -/
private lemma markov_sublevel_of_additive_log {m : ℕ} {x' : V m} {ϱ H Val η M_bd : ℝ}
    (hH : 0 ≤ H) (hVal : 0 ≤ Val) (hη : 0 < η) (hηM : η < M_bd) {g : V m → ℝ}
    (hg_meas : Measurable g)
    (hlint : ∫⁻ y in ball x' ϱ, (negLog (g y) - ENNReal.ofReal H) ∂volume ≤
      ENNReal.ofReal Val * volume (ball x' ϱ)) :
    volume {y ∈ ball x' ϱ | |g y| ≤ η / M_bd} ≤
      ENNReal.ofReal ((H + Val) / Real.log (M_bd / η)) * volume (ball x' ϱ) := by
  have hM_pos : 0 < M_bd := lt_trans hη hηM
  have hlog_pos : 0 < Real.log (M_bd / η) := Real.log_pos ((one_lt_div hη).mpr hηM)
  let S_sub : Set (V m) := {y ∈ ball x' ϱ | |g y| ≤ η / M_bd}
  have hS_meas : MeasurableSet S_sub :=
    measurableSet_ball.inter (measurableSet_le hg_meas.abs measurable_const)
  have hge : ∀ y ∈ S_sub, ENNReal.ofReal (Real.log (M_bd / η)) ≤ negLog (g y) := fun y hy => by
    unfold negLog
    by_cases h0 : g y = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.log_inv]
      have hlog : Real.log |g y| ≤ Real.log (η / M_bd) := Real.log_le_log (abs_pos.mpr h0) hy.2
      have hinv : -Real.log (η / M_bd) = Real.log (M_bd / η) := by rw [← Real.log_inv, inv_div]
      linarith only [hlog, hinv]
  have htot : ∫⁻ y in ball x' ϱ, negLog (g y) ∂volume ≤
      ENNReal.ofReal (H + Val) * volume (ball x' ϱ) := by
    have hpt : ∀ y, negLog (g y) ≤ ENNReal.ofReal H + (negLog (g y) - ENNReal.ofReal H) :=
      fun _ => le_add_tsub
    calc ∫⁻ y in ball x' ϱ, negLog (g y) ∂volume
        ≤ ∫⁻ y in ball x' ϱ, (ENNReal.ofReal H + (negLog (g y) - ENNReal.ofReal H)) ∂volume :=
          lintegral_mono hpt
      _ = (∫⁻ _y in ball x' ϱ, ENNReal.ofReal H ∂volume) +
            (∫⁻ y in ball x' ϱ, (negLog (g y) - ENNReal.ofReal H) ∂volume) :=
          lintegral_add_left measurable_const _
      _ ≤ ENNReal.ofReal H * volume (ball x' ϱ) + ENNReal.ofReal Val * volume (ball x' ϱ) := by
          rw [setLIntegral_const]; exact add_le_add le_rfl hlint
      _ = ENNReal.ofReal (H + Val) * volume (ball x' ϱ) := by
          rw [← add_mul, ← ENNReal.ofReal_add hH hVal]
  have hmark : ENNReal.ofReal (Real.log (M_bd / η)) * volume S_sub ≤
      ENNReal.ofReal (H + Val) * volume (ball x' ϱ) := by
    calc ENNReal.ofReal (Real.log (M_bd / η)) * volume S_sub
        = ∫⁻ _y in S_sub, ENNReal.ofReal (Real.log (M_bd / η)) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in S_sub, negLog (g y) ∂volume := setLIntegral_mono' hS_meas hge
      _ ≤ ∫⁻ y in ball x' ϱ, negLog (g y) ∂volume := lintegral_mono_set fun _ hy => hy.1
      _ ≤ ENNReal.ofReal (H + Val) * volume (ball x' ϱ) := htot
  have hlog_ne0 : ENNReal.ofReal (Real.log (M_bd / η)) ≠ 0 := (ENNReal.ofReal_pos.mpr hlog_pos).ne'
  rw [← ENNReal.mul_le_mul_iff_right hlog_ne0 ENNReal.ofReal_ne_top]
  refine hmark.trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hlog_pos.le, mul_div_cancel₀ _ hlog_pos.ne']

set_option maxHeartbeats 1200000 in
/-- Sharp exponent-1 real-analytic convex tubes from linear-exponent complex neighborhood
extension (`iterate_complex_extension_linear`). -/
theorem analytic_tubes_sharp_of_linear_ext {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    (hlin : ∀ (cd : ComplexBoundaryData d Ω) {K₀ : ℝ}, 0 < K₀ →
      ∃ (C_ext M_bd : ℝ), 1 ≤ C_ext ∧ 1 ≤ M_bd ∧
        ∀ (L q : ℕ), 1 ≤ L → q ≤ L →
          ∀ {w₀ : V d × V d}, Inward Ω w₀ → Real.exp (-K₀ * (L : ℝ)) ≤ inc Ω w₀ →
          ∀ {U : Set ℂ} {y v : ℂ → CV d}, IsOpen U →
            DifferentiableOn ℂ y U → DifferentiableOn ℂ v U →
            (∀ z ∈ U, cd.rC (y z) = 0) →
            (∀ z ∈ U, ‖y z - r2c w₀.1‖ < Real.exp (-C_ext * (L : ℝ))) →
            (∀ z ∈ U, ‖v z - r2c w₀.2‖ < Real.exp (-C_ext * (L : ℝ))) →
            ∃ y_q v_q : ℂ → CV d,
              DifferentiableOn ℂ y_q U ∧ DifferentiableOn ℂ v_q U ∧
              (∀ z ∈ U, ‖y_q z - y z‖ ≤ M_bd ∧ ‖v_q z - v z‖ ≤ M_bd) ∧
              (∀ z ∈ U, ∀ w : V d × V d, Inward Ω w →
                y z = r2c w.1 → v z = r2c w.2 →
                y_q z = r2c (billiardIter Ω q w).1 ∧ v_q z = r2c (billiardIter Ω q w).2)) :
    AnalyticTubesSharp Ω := by
  have hd : 2 ≤ d := hΩ.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsqd : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨RΩ, hRΩ⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
  let R_tot : ℝ := max 1 RΩ
  have hR_tot : 1 ≤ R_tot := le_max_left _ _
  have hΩR : Ω ⊆ closedBall (0 : V d) R_tot := hRΩ.trans (closedBall_subset_closedBall (le_max_right _ _))
  let D : ℝ := max 1 (2 * RΩ) + 1
  have hD_pos : 0 < D := by dsimp only [D]; linarith [le_max_left (1 : ℝ) (2 * RΩ)]
  have hD_lt : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ < D := fun x hx y hy => by
    have hcl : closure Ω ⊆ closedBall (0 : V d) RΩ := closure_minimal hRΩ isClosed_closedBall
    have h1 : ‖x‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hx
    have h2 : ‖y‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hy
    exact (norm_sub_le x y).trans_lt (by dsimp only [D]; linarith [le_max_right (1 : ℝ) (2 * RΩ)])
  obtain ⟨cd⟩ := exists_complex_boundary_data hΩ hana
  obtain ⟨δ_ch, C_ch, hδ_ch, hδ_ch1, hC_ch, hcharts⟩ := exists_uniform_boundary_charts hΩ cd
  obtain ⟨M_at, p_a, ch, hatlas⟩ := exists_finite_boundary_atlas hΩ cd hδ_ch hcharts
  obtain ⟨c_sub, r_cap, hc_sub, hc_sub_le, hr_cap, hsubball⟩ := cap_ball_subball hΩ cd hδ_ch hδ_ch1
  obtain ⟨K₀, c_w, hK₀, hc_w, hwitness⟩ := grazing_witness hΩ hconv hana
  obtain ⟨C_ext, M_bd, hC_ext, hM_bd, hext⟩ := hlin cd (K₀ := K₀) (by linarith)
  have hMabs : |M_bd| = M_bd := abs_of_pos (by linarith only [hM_bd])
  let m : ℕ := 2 * (d - 1)
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (V m) := inferInstance
  let L_inc : ℝ := 2 * Real.sqrt d * cd.M_c + 2
  have hL_inc_pos : 0 < L_inc := by dsimp only [L_inc]; have := cd.hM_c; positivity
  let C_rad : ℝ := C_ext + K₀ + max 0 (Real.log C_ch) + max 0 (Real.log (4 * L_inc)) +
    max 0 (Real.log (128 / δ_ch)) + max 0 (Real.log (1 / r_cap)) +
    max 0 (Real.log (16 / cd.δ_c)) + 4
  have hC_rad_ge1 : 1 ≤ C_rad := by
    dsimp only [C_rad]
    have := le_max_left (0 : ℝ) (Real.log C_ch)
    have := le_max_left (0 : ℝ) (Real.log (4 * L_inc))
    have := le_max_left (0 : ℝ) (Real.log (128 / δ_ch))
    have := le_max_left (0 : ℝ) (Real.log (1 / r_cap))
    have := le_max_left (0 : ℝ) (Real.log (16 / cd.δ_c))
    linarith only [hC_ext, hK₀, ‹0 ≤ max 0 (Real.log C_ch)›, ‹0 ≤ max 0 (Real.log (4 * L_inc))›,
      ‹0 ≤ max 0 (Real.log (128 / δ_ch))›, ‹0 ≤ max 0 (Real.log (1 / r_cap))›,
      ‹0 ≤ max 0 (Real.log (16 / cd.δ_c))›]
  let Λ : ℝ := 1540 * (m : ℝ) * (32 / c_sub) ^ m + 2
  have hΛ_ge2 : 2 ≤ Λ := by
    have hnn : 0 ≤ 1540 * (m : ℝ) * (32 / c_sub) ^ m := by positivity
    dsimp only [Λ]; linarith only [hnn]
  let K_Φ : ℝ := 3 + 2 * D + 12 * (d : ℝ)
  let V₁ : ℝ := (volume (ball (0 : V m) 1)).toReal
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let C_susp : ℝ := (d : ℝ) * K_Φ ^ (d + (d - 1)) * D * (1540 * (m : ℝ)) * (V₁ + 1) + 1
  have hC_susp_ge1 : 1 ≤ C_susp := by
    have hnn : 0 ≤ (d : ℝ) * K_Φ ^ (d + (d - 1)) * D * (1540 * (m : ℝ)) * (V₁ + 1) := by dsimp only [K_Φ]; positivity
    dsimp only [C_susp]; linarith only [hnn]
  let C_pack : ℝ := max 1 (2 * (d : ℝ) * (max 0 (Real.log (64 * (R_tot + 1))) + C_rad) + 1)
  have hC_pack_ge1 : 1 ≤ C_pack := le_max_left _ _
  let C_H0 : ℝ := K₀ + max 0 (Real.log (Real.sqrt d * M_bd / c_w)) + 2
  have hC_H0_ge1 : 1 ≤ C_H0 := by
    dsimp only [C_H0]; linarith only [hK₀, le_max_left (0 : ℝ) (Real.log (Real.sqrt d * M_bd / c_w))]
  let C_cap : ℝ := max 1 (C_susp + C_pack + C_H0 + max 0 (Real.log Λ) + 10)
  have hC_cap_ge1 : 1 ≤ C_cap := le_max_left _ _
  have hcap_bd : ∀ (L q : ℕ), 2 ≤ L → q ≤ L → 1 ≤ q →
      ∀ {η : ℝ}, 0 < η → η < M_bd →
        liouville Ω {z : State d | ∃ w ∈ Cap Ω (Real.exp (-K₀ * (L : ℝ))),
          ∃ τ ∈ Ioo (0 : ℝ) D, z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧
          ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} ≤
        ENNReal.ofReal (C_cap * Real.exp (Real.exp (C_cap * (L : ℝ))) /
          Real.log (M_bd / η)) := by
    intro L q hL2 hqL hq1 η hη hηM
    have hL1 : 1 ≤ L := by omega
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    let b_L : ℝ := Real.exp (-K₀ * (L : ℝ))
    let ϱ_L : ℝ := Real.exp (-C_rad * (L : ℝ))
    let r_sep : ℝ := ϱ_L / 32
    have hbL_pos : 0 < b_L := Real.exp_pos _
    have hbL_le4 : b_L ≤ 1 / 4 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [he1, this]
      have h1 : Real.exp (-K₀ * (L : ℝ)) ≤ Real.exp (-2) :=
        Real.exp_le_exp.mpr (by nlinarith only [hK₀, hL_ge2])
      rw [Real.exp_neg] at h1
      have h2 : (Real.exp 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he2
      linarith only [h1, h2]
    have hbL_lt1 : b_L < 1 := by linarith only [hbL_le4]
    have hϱ_pos : 0 < ϱ_L := Real.exp_pos _
    have hr_sep_pos : 0 < r_sep := by dsimp only [r_sep]; positivity
    have hexp_le_of_log : ∀ {A X : ℝ}, 0 < X → max 0 (Real.log X) ≤ A → Real.exp (-A) ≤ X⁻¹ := fun {A X} hX hA => by
      have h1 : Real.log X ≤ A := (le_max_right 0 (Real.log X)).trans hA
      calc Real.exp (-A) ≤ Real.exp (-Real.log X) := Real.exp_le_exp.mpr (by linarith)
        _ = X⁻¹ := by rw [Real.exp_neg, Real.exp_log hX]
    have hCrad_mul : ∀ a : ℝ, 0 ≤ a → a ≤ C_rad → a ≤ C_rad * (L : ℝ) := fun a _ hle =>
      hle.trans (le_mul_of_one_le_right (by linarith only [hC_rad_ge1]) hL_ge1)
    have hϱ_eq : ϱ_L = Real.exp (-(C_rad * (L : ℝ))) := by dsimp only [ϱ_L]; congr 1; ring
    have hϱ_δ128 : ϱ_L ≤ δ_ch / 128 := by
      have h1 := hexp_le_of_log (A := C_rad * (L : ℝ)) (X := 128 / δ_ch) (by positivity)
        (hCrad_mul _ (le_max_left _ _) (by
          dsimp only [C_rad]
          have := le_max_left (0 : ℝ) (Real.log C_ch)
          have := le_max_left (0 : ℝ) (Real.log (4 * L_inc))
          have := le_max_left (0 : ℝ) (Real.log (1 / r_cap))
          have := le_max_left (0 : ℝ) (Real.log (16 / cd.δ_c))
          linarith only [hC_ext, hK₀, ‹0 ≤ max 0 (Real.log C_ch)›, ‹0 ≤ max 0 (Real.log (4 * L_inc))›,
            ‹0 ≤ max 0 (Real.log (1 / r_cap))›, ‹0 ≤ max 0 (Real.log (16 / cd.δ_c))›]))
      rw [inv_div] at h1; rw [hϱ_eq]; exact h1
    have hϱ_rcap : ϱ_L ≤ r_cap := by
      have h1 := hexp_le_of_log (A := C_rad * (L : ℝ)) (X := 1 / r_cap) (by positivity)
        (hCrad_mul _ (le_max_left _ _) (by
          dsimp only [C_rad]
          have := le_max_left (0 : ℝ) (Real.log C_ch)
          have := le_max_left (0 : ℝ) (Real.log (4 * L_inc))
          have := le_max_left (0 : ℝ) (Real.log (128 / δ_ch))
          have := le_max_left (0 : ℝ) (Real.log (16 / cd.δ_c))
          linarith only [hC_ext, hK₀, ‹0 ≤ max 0 (Real.log C_ch)›, ‹0 ≤ max 0 (Real.log (4 * L_inc))›,
            ‹0 ≤ max 0 (Real.log (128 / δ_ch))›, ‹0 ≤ max 0 (Real.log (16 / cd.δ_c))›]))
      rw [one_div, inv_inv] at h1; rw [hϱ_eq]; exact h1
    have hϱ_cd : 8 * ϱ_L < cd.δ_c := by
      have h1 := hexp_le_of_log (A := C_rad * (L : ℝ)) (X := 16 / cd.δ_c) (by have := cd.hδ_c; positivity)
        (hCrad_mul _ (le_max_left _ _) (by
          dsimp only [C_rad]
          have := le_max_left (0 : ℝ) (Real.log C_ch)
          have := le_max_left (0 : ℝ) (Real.log (4 * L_inc))
          have := le_max_left (0 : ℝ) (Real.log (128 / δ_ch))
          have := le_max_left (0 : ℝ) (Real.log (1 / r_cap))
          linarith only [hC_ext, hK₀, ‹0 ≤ max 0 (Real.log C_ch)›, ‹0 ≤ max 0 (Real.log (4 * L_inc))›,
            ‹0 ≤ max 0 (Real.log (128 / δ_ch))›, ‹0 ≤ max 0 (Real.log (1 / r_cap))›]))
      rw [inv_div] at h1; rw [hϱ_eq]; linarith only [h1, cd.hδ_c]
    have hϱ_ext : C_ch * ϱ_L < Real.exp (-C_ext * (L : ℝ)) := by
      have h1 : Real.log C_ch + (-C_rad * (L : ℝ)) < -C_ext * (L : ℝ) := by
        have hlogC : Real.log C_ch ≤ max 0 (Real.log C_ch) := le_max_right _ _
        have hdiff : C_ext + max 0 (Real.log C_ch) + 1 ≤ C_rad := by
          dsimp only [C_rad]
          have := le_max_left (0 : ℝ) (Real.log (4 * L_inc))
          have := le_max_left (0 : ℝ) (Real.log (128 / δ_ch))
          have := le_max_left (0 : ℝ) (Real.log (1 / r_cap))
          have := le_max_left (0 : ℝ) (Real.log (16 / cd.δ_c))
          linarith only [hK₀, ‹0 ≤ max 0 (Real.log (4 * L_inc))›, ‹0 ≤ max 0 (Real.log (128 / δ_ch))›,
            ‹0 ≤ max 0 (Real.log (1 / r_cap))›, ‹0 ≤ max 0 (Real.log (16 / cd.δ_c))›]
        have hm1 : (max 0 (Real.log C_ch) + 1) ≤ (max 0 (Real.log C_ch) + 1) * (L : ℝ) :=
          le_mul_of_one_le_right (by linarith only [le_max_left (0 : ℝ) (Real.log C_ch)]) hL_ge1
        nlinarith only [hlogC, hdiff, hm1, hL_ge1]
      calc C_ch * ϱ_L = Real.exp (Real.log C_ch) * Real.exp (-C_rad * (L : ℝ)) := by
            rw [Real.exp_log (by linarith only [hC_ch])]
        _ = Real.exp (Real.log C_ch + (-C_rad * (L : ℝ))) := (Real.exp_add _ _).symm
        _ < Real.exp (-C_ext * (L : ℝ)) := Real.exp_lt_exp.mpr h1
    have hϱ_inc : 4 * L_inc * ϱ_L ≤ b_L := by
      have hlogL : Real.log (4 * L_inc) ≤ max 0 (Real.log (4 * L_inc)) := le_max_right _ _
      have hdiff : K₀ + max 0 (Real.log (4 * L_inc)) + 1 ≤ C_rad := by
        dsimp only [C_rad]
        have := le_max_left (0 : ℝ) (Real.log C_ch)
        have := le_max_left (0 : ℝ) (Real.log (128 / δ_ch))
        have := le_max_left (0 : ℝ) (Real.log (1 / r_cap))
        have := le_max_left (0 : ℝ) (Real.log (16 / cd.δ_c))
        linarith only [hC_ext, ‹0 ≤ max 0 (Real.log C_ch)›, ‹0 ≤ max 0 (Real.log (128 / δ_ch))›,
          ‹0 ≤ max 0 (Real.log (1 / r_cap))›, ‹0 ≤ max 0 (Real.log (16 / cd.δ_c))›]
      have h1 : Real.log (4 * L_inc) + (-C_rad * (L : ℝ)) ≤ -K₀ * (L : ℝ) := by
        have hm1 : max 0 (Real.log (4 * L_inc)) ≤ max 0 (Real.log (4 * L_inc)) * (L : ℝ) :=
          le_mul_of_one_le_right (le_max_left _ _) hL_ge1
        nlinarith only [hlogL, hdiff, hm1, hL_ge1]
      calc 4 * L_inc * ϱ_L = Real.exp (Real.log (4 * L_inc)) * Real.exp (-C_rad * (L : ℝ)) := by
            rw [Real.exp_log (by positivity)]
        _ = Real.exp (Real.log (4 * L_inc) + (-C_rad * (L : ℝ))) := (Real.exp_add _ _).symm
        _ ≤ b_L := Real.exp_le_exp.mpr h1
    have hr_sep_le1 : r_sep ≤ 1 := by dsimp only [r_sep]; linarith only [hϱ_δ128, hδ_ch1]
    obtain ⟨w_star, hw_inw, hw_inc, hw_disp⟩ := hwitness L hL1
    have hw_cap : w_star ∈ Cap Ω b_L := ⟨hw_inw.1, hw_inw.2.1, hw_inc.symm.le⟩
    obtain ⟨S, hwS, hS_cap, _, hS_cov, hS_card⟩ :=
      exists_maximal_net hΩ hR_tot hΩR hr_sep_pos hr_sep_le1 hw_cap
    let H₀ : ℝ := C_H0 * (L : ℝ)
    have hH₀_ge1 : 1 ≤ H₀ := by dsimp only [H₀]; nlinarith only [hC_H0_ge1, hL_ge1]
    have hw_coord : ∃ i : Fin d, Real.exp (-H₀) ≤ |((billiardIter Ω q w_star).1 - w_star.1) i| / M_bd := by
      have hdisp := hw_disp q hq1 hqL
      have hex : ∃ i : Fin d, c_w * b_L / Real.sqrt d ≤ |((billiardIter Ω q w_star).1 - w_star.1) i| := by
        by_contra hall
        push Not at hall
        have hsq : ‖(billiardIter Ω q w_star).1 - w_star.1‖ ^ 2 < (c_w * b_L) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hlt : ∑ i : Fin d, ‖((billiardIter Ω q w_star).1 - w_star.1) i‖ ^ 2 <
              ∑ _i : Fin d, (c_w * b_L / Real.sqrt d) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i _ => by
              rw [Real.norm_eq_abs]
              exact pow_lt_pow_left₀ (hall i) (abs_nonneg _) (by decide)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
            Real.sq_sqrt (Nat.cast_nonneg d), mul_div_cancel₀ _ hd_pos.ne'] at hlt
          exact hlt
        nlinarith [norm_nonneg ((billiardIter Ω q w_star).1 - w_star.1), mul_pos hc_w hbL_pos, hdisp]
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, le_trans ?_ ((div_le_div_iff_of_pos_right (by linarith only [hM_bd])).mpr hi)⟩
      have hrew : c_w * b_L / Real.sqrt d / M_bd = (Real.sqrt d * M_bd / c_w)⁻¹ * b_L := by
        field_simp [hc_w.ne', show M_bd ≠ 0 by linarith, show Real.sqrt d ≠ 0 by positivity]
      rw [hrew]
      have hlog : Real.exp (-(max 0 (Real.log (Real.sqrt d * M_bd / c_w)))) ≤ (Real.sqrt d * M_bd / c_w)⁻¹ :=
        hexp_le_of_log (by positivity) le_rfl
      calc Real.exp (-H₀)
          ≤ Real.exp (-(max 0 (Real.log (Real.sqrt d * M_bd / c_w))) + (-K₀ * (L : ℝ))) := by
            apply Real.exp_le_exp.mpr; dsimp only [H₀, C_H0]
            have h1 : max 0 (Real.log (Real.sqrt d * M_bd / c_w)) ≤
                max 0 (Real.log (Real.sqrt d * M_bd / c_w)) * (L : ℝ) :=
              le_mul_of_one_le_right (le_max_left _ _) hL_ge1
            nlinarith only [h1, hL_ge1]
        _ = Real.exp (-(max 0 (Real.log (Real.sqrt d * M_bd / c_w)))) * b_L := Real.exp_add _ _
        _ ≤ (Real.sqrt d * M_bd / c_w)⁻¹ * b_L := mul_le_mul_of_nonneg_right hlog hbL_pos.le
    have hprop : ∀ k : ℕ, ∀ s ∈ reachNet S w_star r_sep k,
        ∃ w_s ∈ Cap Ω b_L, dist w_s s < ϱ_L / 16 ∧
          ∃ i : Fin d, Real.exp (-(Λ ^ k * H₀)) ≤ |((billiardIter Ω q w_s).1 - w_s.1) i| / M_bd := by
      intro k
      induction k with
      | zero =>
        intro s hs
        rw [reachNet, Finset.mem_singleton] at hs; rw [hs]
        obtain ⟨i, hi⟩ := hw_coord
        exact ⟨w_star, hw_cap, by rw [dist_self]; positivity, i, by simpa using hi⟩
      | succ k ih =>
        intro s hs
        rcases Finset.mem_union.mp hs with hs_old | hs_new
        · obtain ⟨w_s, hw_c, hw_d, i, hi⟩ := ih s hs_old
          refine ⟨w_s, hw_c, hw_d, i, le_trans ?_ hi⟩
          apply Real.exp_le_exp.mpr
          have hpow : Λ ^ k ≤ Λ ^ (k + 1) := by
            rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) k) (by linarith)
          nlinarith only [hpow, hH₀_ge1]
        · obtain ⟨hsS, s', hs'R, hdss'⟩ := Finset.mem_filter.mp hs_new
          obtain ⟨w', hw'_cap, hw'_dist, i, hi⟩ := ih s' hs'R
          obtain ⟨a, ha⟩ := hatlas s' (hS_cap s' (reachNet_subset hwS r_sep k hs'R)).1
            (hS_cap s' (reachNet_subset hwS r_sep k hs'R)).2.1
          have hw'_pa : dist w' (p_a a) < δ_ch / 32 := by
            calc dist w' (p_a a) ≤ dist w' s' + dist s' (p_a a) := dist_triangle _ _ _
              _ < ϱ_L / 16 + δ_ch / 64 := add_lt_add hw'_dist ha
              _ ≤ δ_ch / 32 := by linarith only [hϱ_δ128, hδ_ch]
          have hs_pa : dist s (p_a a) < δ_ch / 32 := by
            calc dist s (p_a a) ≤ dist s s' + dist s' (p_a a) := dist_triangle _ _ _
              _ < 2 * r_sep + δ_ch / 64 := add_lt_add hdss' ha
              _ ≤ δ_ch / 32 := by dsimp only [r_sep]; linarith only [hϱ_δ128, hδ_ch]
          obtain ⟨x', hx'_2, hx'_eq⟩ := (ch a).surj w' hw'_cap.1 hw'_cap.2.1 (by linarith only [hw'_pa, hδ_ch])
          obtain ⟨x, hx_2, hx_eq⟩ := (ch a).surj s (hS_cap s hsS).1 (hS_cap s hsS).2.1 (by linarith only [hs_pa, hδ_ch])
          have hx'_16 : x' ∈ ball (0 : V m) (δ_ch / 16) := by
            rw [mem_ball, dist_eq_norm, sub_zero]
            have hlo := (ch a).lip_lo x' (ball_subset_ball (by linarith only [hδ_ch]) hx'_2) 0 (mem_ball_self hδ_ch)
            rw [hx'_eq, (ch a).map_zero, sub_zero] at hlo; linarith only [hlo, hw'_pa]
          have hx_16 : x ∈ ball (0 : V m) (δ_ch / 16) := by
            rw [mem_ball, dist_eq_norm, sub_zero]
            have hlo := (ch a).lip_lo x (ball_subset_ball (by linarith only [hδ_ch]) hx_2) 0 (mem_ball_self hδ_ch)
            rw [hx_eq, (ch a).map_zero, sub_zero] at hlo; linarith only [hlo, hs_pa]
          have hxx' : ‖x - x'‖ < ϱ_L / 4 := by
            have hlo := (ch a).lip_lo x (ball_subset_ball (by linarith only [hδ_ch]) hx_2)
              x' (ball_subset_ball (by linarith only [hδ_ch]) hx'_2)
            rw [hx_eq, hx'_eq] at hlo
            have hdsw : dist s w' < ϱ_L / 8 := by
              calc dist s w' ≤ dist s s' + dist s' w' := dist_triangle _ _ _
                _ < 2 * r_sep + ϱ_L / 16 := add_lt_add hdss' (by rw [dist_comm]; exact hw'_dist)
                _ = ϱ_L / 8 := by dsimp only [r_sep]; ring
            linarith only [hlo, hdsw]
          have hHk_ge1 : 1 ≤ Λ ^ k * H₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hH₀_ge1
          have hlint := (chart_coord_log_lintegral_linear hΩ hconv hana cd hδ_ch hM_bd hext (ch a) hL1 hqL
            hϱ_pos (by linarith only [hϱ_δ128, hδ_ch]) hϱ_cd hϱ_ext hϱ_inc hHk_ge1 hx'_16
            (by rw [hx'_eq]; exact hw'_cap) i (by rw [hx'_eq]; exact hi)).2
          obtain ⟨x₁, hx₁_sub⟩ := hsubball (ch a) hbL_pos hbL_le4 hx_16 (by rw [hx_eq]; exact hS_cap s hsS)
            (r := ϱ_L / 32) (by positivity) (le_min (by linarith only [hϱ_δ128, hδ_ch]) (by linarith only [hϱ_rcap, hϱ_pos]))
          have hB1_sub : ball x₁ (c_sub * (ϱ_L / 32)) ⊆ ball x' ϱ_L := fun y hy => by
            have hyx : ‖y - x‖ < ϱ_L / 32 := by simpa [mem_ball, dist_eq_norm] using (hx₁_sub hy).1
            rw [mem_ball, dist_eq_norm]
            calc ‖y - x'‖ ≤ ‖y - x‖ + ‖x - x'‖ := by simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - x')
              _ < ϱ_L / 32 + ϱ_L / 4 := add_lt_add hyx hxx'
              _ < ϱ_L := by linarith only [hϱ_pos]
          obtain ⟨y₁, hy₁_in, hy₁_val⟩ := subball_witness_of_log_lintegral hm_pos hϱ_pos (by positivity) hHk_ge1 hB1_sub hlint
          have hratio : ϱ_L / (c_sub * (ϱ_L / 32)) = 32 / c_sub := by field_simp [hϱ_pos.ne', hc_sub.ne']
          rw [hratio] at hy₁_val
          have hy₁_in2 : y₁ ∈ ball x' (2 * ϱ_L) := ball_subset_ball (by linarith only [hϱ_pos]) (hB1_sub hy₁_in)
          dsimp only [chartDispCoord] at hy₁_val
          rw [indicator_of_mem hy₁_in2, abs_div, hMabs] at hy₁_val
          have hy₁_x : ‖y₁ - x‖ < ϱ_L / 32 := by simpa [mem_ball, dist_eq_norm] using (hx₁_sub hy₁_in).1
          have hdist_y1 : dist ((ch a).Ψ y₁) s < ϱ_L / 16 := by
            have hy₁_ch : y₁ ∈ ball (0 : V m) δ_ch := by
              rw [mem_ball, dist_eq_norm, sub_zero]
              have hxn : ‖x‖ < δ_ch / 16 := by simpa [mem_ball, dist_eq_norm] using hx_16
              calc ‖y₁‖ ≤ ‖y₁ - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y₁ - x) x
                _ < ϱ_L / 32 + δ_ch / 16 := add_lt_add hy₁_x hxn
                _ ≤ δ_ch := by linarith only [hϱ_δ128, hδ_ch]
            have hhi := (ch a).lip_hi y₁ hy₁_ch x (ball_subset_ball (by linarith only [hδ_ch]) hx_2)
            rw [hx_eq] at hhi; linarith only [hhi, hy₁_x]
          refine ⟨(ch a).Ψ y₁, (hx₁_sub hy₁_in).2, hdist_y1, i, ?_⟩
          have hpow : (1540 * (m : ℝ) * (32 / c_sub) ^ m + 2) * (Λ ^ k * H₀) = Λ ^ (k + 1) * H₀ := by
            dsimp only [Λ]; rw [pow_succ']; ring
          rwa [hpow] at hy₁_val
    have hreach_all : reachNet S w_star r_sep S.card = S :=
      reachNet_complete hΩ hconv hbL_pos hbL_lt1 hr_sep_pos hwS hS_cap hS_cov
    let H_fin : ℝ := Λ ^ S.card * H₀
    have hH_fin_ge1 : 1 ≤ H_fin := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hH₀_ge1
    have hcover_piece : ∀ s ∈ S,
        ∃ (a : Fin M_at) (x_s : V m) (i : Fin d),
          (∀ z : State d, (∃ w ∈ Cap Ω b_L, dist w s < r_sep ∧ ∃ τ ∈ Ioo (0 : ℝ) D,
            z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧ ‖(billiardIter Ω q w).1 - w.1‖ ≤ η) →
            z ∈ chartSusp (ch a) D {y ∈ ball x_s ϱ_L | |chartDispCoord (ch a) q i M_bd x_s ϱ_L y| ≤ η / M_bd}) ∧
          liouville Ω (chartSusp (ch a) D
            {y ∈ ball x_s ϱ_L | |chartDispCoord (ch a) q i M_bd x_s ϱ_L y| ≤ η / M_bd}) ≤
            ENNReal.ofReal (C_susp * H_fin / Real.log (M_bd / η)) := by
      intro s hsS
      have hsR : s ∈ reachNet S w_star r_sep S.card := hreach_all.symm ▸ hsS
      obtain ⟨w_s, hws_cap, hws_dist, i, hi⟩ := hprop S.card s hsR
      obtain ⟨a, ha⟩ := hatlas s (hS_cap s hsS).1 (hS_cap s hsS).2.1
      have hws_pa : dist w_s (p_a a) < δ_ch / 32 := by
        calc dist w_s (p_a a) ≤ dist w_s s + dist s (p_a a) := dist_triangle _ _ _
          _ < ϱ_L / 16 + δ_ch / 64 := add_lt_add hws_dist ha
          _ ≤ δ_ch / 32 := by linarith only [hϱ_δ128, hδ_ch]
      obtain ⟨x_s, hxs_2, hxs_eq⟩ := (ch a).surj w_s hws_cap.1 hws_cap.2.1 (by linarith only [hws_pa, hδ_ch])
      have hxs_16 : x_s ∈ ball (0 : V m) (δ_ch / 16) := by
        rw [mem_ball, dist_eq_norm, sub_zero]
        have hlo := (ch a).lip_lo x_s (ball_subset_ball (by linarith only [hδ_ch]) hxs_2) 0 (mem_ball_self hδ_ch)
        rw [hxs_eq, (ch a).map_zero, sub_zero] at hlo; linarith only [hlo, hws_pa]
      refine ⟨a, x_s, i, ?_, ?_⟩
      · rintro z ⟨w, hw_cap, hws, τ, hτ, hz1, hz2, hdisp⟩
        have hw_pa : dist w (p_a a) < δ_ch / 32 := by
          calc dist w (p_a a) ≤ dist w s + dist s (p_a a) := dist_triangle _ _ _
            _ < r_sep + δ_ch / 64 := add_lt_add hws ha
            _ ≤ δ_ch / 32 := by dsimp only [r_sep]; linarith only [hϱ_δ128, hδ_ch]
        obtain ⟨y, hy_2, hy_eq⟩ := (ch a).surj w hw_cap.1 hw_cap.2.1 (by linarith only [hw_pa, hδ_ch])
        have hy_ball : y ∈ ball x_s ϱ_L := by
          rw [mem_ball, dist_eq_norm]
          have hlo := (ch a).lip_lo y (ball_subset_ball (by linarith only [hδ_ch]) hy_2)
            x_s (ball_subset_ball (by linarith only [hδ_ch]) hxs_2)
          rw [hy_eq, hxs_eq] at hlo
          have hdw : dist w w_s < ϱ_L / 8 := by
            calc dist w w_s ≤ dist w s + dist s w_s := dist_triangle _ _ _
              _ < r_sep + ϱ_L / 16 := add_lt_add hws (by rw [dist_comm]; exact hws_dist)
              _ < ϱ_L / 8 := by dsimp only [r_sep]; linarith only [hϱ_pos]
          linarith only [hlo, hdw, hϱ_pos]
        have hy_ball2 : y ∈ ball x_s (2 * ϱ_L) := ball_subset_ball (by linarith only [hϱ_pos]) hy_ball
        have hval_le : |chartDispCoord (ch a) q i M_bd x_s ϱ_L y| ≤ η / M_bd := by
          dsimp only [chartDispCoord]
          rw [indicator_of_mem hy_ball2, hy_eq, abs_div, hMabs]
          have hcoord : |((billiardIter Ω q w).1 - w.1) i| ≤ ‖(billiardIter Ω q w).1 - w.1‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((billiardIter Ω q w).1 - w.1) i
          exact (div_le_div_iff_of_pos_right (by linarith only [hM_bd])).mpr (hcoord.trans hdisp)
        exact ⟨y, ⟨⟨hy_ball, hval_le⟩, ball_subset_ball (by linarith only [hδ_ch]) hy_2⟩, τ, hτ,
          by rw [hy_eq]; exact hz1, by rw [hy_eq]; exact hz2⟩
      · obtain ⟨hg_meas, hlint⟩ := chart_coord_log_lintegral_linear hΩ hconv hana cd hδ_ch hM_bd hext (ch a) hL1 hqL
          hϱ_pos (by linarith only [hϱ_δ128, hδ_ch]) hϱ_cd hϱ_ext hϱ_inc hH_fin_ge1 hxs_16
          (by rw [hxs_eq]; exact hws_cap) i (by rw [hxs_eq]; exact hi)
        have hmark := markov_sublevel_of_log_lintegral hH_fin_ge1 hη hηM hg_meas hlint
        have hsusp := liouville_chartSusp_le hΩ (ch a) hD_pos
          {y ∈ ball x_s ϱ_L | |chartDispCoord (ch a) q i M_bd x_s ϱ_L y| ≤ η / M_bd}
        have hdim : Module.finrank ℝ (V m) = m := finrank_euclideanSpace_fin
        have hvol_le : volume (ball x_s ϱ_L) ≤ ENNReal.ofReal (V₁ + 1) := by
          rw [Measure.addHaar_ball volume x_s hϱ_pos.le, hdim]
          have hϱ_le1 : ϱ_L ^ m ≤ 1 := pow_le_one₀ hϱ_pos.le (by linarith only [hϱ_δ128, hδ_ch1])
          have hfin : volume (ball (0 : V m) 1) ≠ ⊤ := measure_ball_lt_top.ne
          calc ENNReal.ofReal (ϱ_L ^ m) * volume (ball (0 : V m) 1)
              ≤ 1 * volume (ball (0 : V m) 1) := mul_le_mul_left (ENNReal.ofReal_le_one.mpr hϱ_le1) _
            _ = ENNReal.ofReal V₁ := by rw [one_mul, ENNReal.ofReal_toReal hfin]
            _ ≤ ENNReal.ofReal (V₁ + 1) := ENNReal.ofReal_le_ofReal (by linarith)
        have hlog_pos : 0 < Real.log (M_bd / η) := Real.log_pos ((one_lt_div hη).mpr hηM)
        refine hsusp.trans ?_
        refine (mul_le_mul_right (hmark.trans (mul_le_mul_right hvol_le _)) _).trans ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hrearr : (d : ℝ) * K_Φ ^ (d + (d - 1)) * D *
              (1540 * (m : ℝ) * H_fin / Real.log (M_bd / η)) * (V₁ + 1) =
            ((d : ℝ) * K_Φ ^ (d + (d - 1)) * D * (1540 * (m : ℝ)) * (V₁ + 1)) * H_fin /
              Real.log (M_bd / η) := by ring
        rw [hrearr]
        apply div_le_div_of_nonneg_right _ hlog_pos.le
        exact mul_le_mul_of_nonneg_right (by dsimp only [C_susp]; linarith) (by linarith only [hH_fin_ge1])
    have hlog_pos : 0 < Real.log (M_bd / η) := Real.log_pos ((one_lt_div hη).mpr hηM)
    have hsub_union : {z : State d | ∃ w ∈ Cap Ω b_L, ∃ τ ∈ Ioo (0 : ℝ) D,
          z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧ ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} ⊆
        ⋃ s ∈ S, {z : State d | ∃ w ∈ Cap Ω b_L, dist w s < r_sep ∧ ∃ τ ∈ Ioo (0 : ℝ) D,
          z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧ ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} := by
      rintro z ⟨w, hw_cap, τ, hτ, hz1, hz2, hdisp⟩
      obtain ⟨s, hsS, hds⟩ := hS_cov w hw_cap
      exact mem_biUnion hsS ⟨w, hw_cap, hds, τ, hτ, hz1, hz2, hdisp⟩
    have htot_meas : liouville Ω {z : State d | ∃ w ∈ Cap Ω b_L, ∃ τ ∈ Ioo (0 : ℝ) D,
          z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧ ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} ≤
        ENNReal.ofReal ((S.card : ℝ) * C_susp * H_fin / Real.log (M_bd / η)) := by
      have h1 := (measure_mono (μ := liouville Ω) hsub_union).trans (measure_biUnion_finset_le S _)
      have h2 : ∑ s ∈ S, liouville Ω {z : State d | ∃ w ∈ Cap Ω b_L, dist w s < r_sep ∧ ∃ τ ∈ Ioo (0 : ℝ) D,
            z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧ ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} ≤
          ∑ _s ∈ S, ENNReal.ofReal (C_susp * H_fin / Real.log (M_bd / η)) := by
        refine Finset.sum_le_sum fun s hsS => ?_
        obtain ⟨a, x_s, i, hsub_s, hbd_s⟩ := hcover_piece s hsS
        exact (measure_mono (fun z hz => hsub_s z hz)).trans hbd_s
      refine (h1.trans h2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      ring_nf; exact le_rfl
    refine htot_meas.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hlog_pos.le))
    have hScard_exp : (S.card : ℝ) ≤ Real.exp (C_pack * (L : ℝ)) := by
      have hinv : r_sep⁻¹ = 32 * Real.exp (C_rad * (L : ℝ)) := by
        dsimp only [r_sep, ϱ_L]
        rw [div_eq_mul_inv, mul_inv, inv_inv, show -C_rad * (L : ℝ) = -(C_rad * (L : ℝ)) by ring, Real.exp_neg, inv_inv, mul_comm]
      have hbase : 2 * (R_tot + 1) / r_sep ≤
          Real.exp ((max 0 (Real.log (64 * (R_tot + 1))) + C_rad) * (L : ℝ)) := by
        rw [div_eq_mul_inv, hinv]
        have hrew : 2 * (R_tot + 1) * (32 * Real.exp (C_rad * (L : ℝ))) =
            (64 * (R_tot + 1)) * Real.exp (C_rad * (L : ℝ)) := by ring
        rw [hrew]
        have hlog1 : 64 * (R_tot + 1) ≤ Real.exp (max 0 (Real.log (64 * (R_tot + 1))) * (L : ℝ)) := by
          have h1 : Real.log (64 * (R_tot + 1)) ≤ max 0 (Real.log (64 * (R_tot + 1))) * (L : ℝ) :=
            (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) hL_ge1)
          calc 64 * (R_tot + 1) = Real.exp (Real.log (64 * (R_tot + 1))) := (Real.exp_log (by positivity)).symm
            _ ≤ Real.exp (max 0 (Real.log (64 * (R_tot + 1))) * (L : ℝ)) := Real.exp_le_exp.mpr h1
        calc (64 * (R_tot + 1)) * Real.exp (C_rad * (L : ℝ))
            ≤ Real.exp (max 0 (Real.log (64 * (R_tot + 1))) * (L : ℝ)) * Real.exp (C_rad * (L : ℝ)) :=
              mul_le_mul_of_nonneg_right hlog1 (Real.exp_pos _).le
          _ = Real.exp ((max 0 (Real.log (64 * (R_tot + 1))) + C_rad) * (L : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
      calc (S.card : ℝ) ≤ ((R_tot + 1) / (r_sep / 2)) ^ (2 * d) := hS_card
        _ = (2 * (R_tot + 1) / r_sep) ^ (2 * d) := by congr 1; ring
        _ ≤ (Real.exp ((max 0 (Real.log (64 * (R_tot + 1))) + C_rad) * (L : ℝ))) ^ (2 * d) :=
            pow_le_pow_left₀ (by positivity) hbase (2 * d)
        _ = Real.exp (((2 * d : ℕ) : ℝ) * ((max 0 (Real.log (64 * (R_tot + 1))) + C_rad) * (L : ℝ))) := by
            rw [← Real.exp_natCast_mul]
        _ ≤ Real.exp (C_pack * (L : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have h1 : 2 * (d : ℝ) * (max 0 (Real.log (64 * (R_tot + 1))) + C_rad) ≤ C_pack :=
              le_trans (by linarith) (le_max_right 1 _)
            push_cast; nlinarith only [h1, hL_ge1]
    have hΛ_pow : Λ ^ S.card ≤ Real.exp (Real.exp ((C_pack + max 0 (Real.log Λ)) * (L : ℝ))) := by
      have hlogΛ_nn : 0 ≤ Real.log Λ := Real.log_nonneg (by linarith only [hΛ_ge2])
      have h1 : Λ ^ S.card = Real.exp ((S.card : ℝ) * Real.log Λ) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith only [hΛ_ge2]), mul_comm]
      rw [h1]
      apply Real.exp_le_exp.mpr
      have hlog_le : Real.log Λ ≤ Real.exp (max 0 (Real.log Λ) * (L : ℝ)) := by
        calc Real.log Λ ≤ max 0 (Real.log Λ) := le_max_right _ _
          _ ≤ max 0 (Real.log Λ) * (L : ℝ) := le_mul_of_one_le_right (le_max_left _ _) hL_ge1
          _ ≤ Real.exp (max 0 (Real.log Λ) * (L : ℝ)) := by linarith [Real.add_one_le_exp (max 0 (Real.log Λ) * (L : ℝ))]
      calc (S.card : ℝ) * Real.log Λ
          ≤ Real.exp (C_pack * (L : ℝ)) * Real.exp (max 0 (Real.log Λ) * (L : ℝ)) :=
            mul_le_mul hScard_exp hlog_le hlogΛ_nn (Real.exp_pos _).le
        _ = Real.exp ((C_pack + max 0 (Real.log Λ)) * (L : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hH0_le : H₀ ≤ Real.exp (C_H0 * (L : ℝ)) := by
      calc H₀ = C_H0 * (L : ℝ) := rfl
        _ ≤ Real.exp (C_H0 * (L : ℝ)) := by linarith [Real.add_one_le_exp (C_H0 * (L : ℝ))]
    have hCsusp_le : C_susp ≤ C_cap := by
      have : C_susp + C_pack + C_H0 + max 0 (Real.log Λ) + 10 ≤ C_cap := le_max_right _ _
      linarith only [this, hC_pack_ge1, hC_H0_ge1, le_max_left (0 : ℝ) (Real.log Λ)]
    have hprod_le : (S.card : ℝ) * H_fin ≤ Real.exp (Real.exp (C_cap * (L : ℝ))) := by
      dsimp only [H_fin]
      have hmul : (S.card : ℝ) * (Λ ^ S.card * H₀) ≤
          Real.exp (C_pack * (L : ℝ)) * Real.exp (C_H0 * (L : ℝ)) *
            Real.exp (Real.exp ((C_pack + max 0 (Real.log Λ)) * (L : ℝ))) := by
        have h1 : (S.card : ℝ) * H₀ ≤ Real.exp (C_pack * (L : ℝ)) * Real.exp (C_H0 * (L : ℝ)) :=
          mul_le_mul hScard_exp hH0_le (by linarith only [hH₀_ge1]) (Real.exp_pos _).le
        have h2 := mul_le_mul h1 hΛ_pow (pow_nonneg (by linarith only [hΛ_ge2]) S.card) (by positivity)
        linarith only [h2]
      refine hmul.trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsum1 : C_pack * (L : ℝ) + C_H0 * (L : ℝ) ≤ Real.exp ((C_pack + C_H0) * (L : ℝ)) := by
        have heq : C_pack * (L : ℝ) + C_H0 * (L : ℝ) = (C_pack + C_H0) * (L : ℝ) := by ring
        rw [heq]; linarith [Real.add_one_le_exp ((C_pack + C_H0) * (L : ℝ))]
      have hB : C_pack + C_H0 + max 0 (Real.log Λ) + 2 ≤ C_cap := by
        have : C_susp + C_pack + C_H0 + max 0 (Real.log Λ) + 10 ≤ C_cap := le_max_right _ _
        linarith only [this, hC_susp_ge1]
      have he1 : Real.exp ((C_pack + C_H0) * (L : ℝ)) ≤ Real.exp ((C_cap - 1) * (L : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hB, hL_ge1, le_max_left (0 : ℝ) (Real.log Λ)])
      have he2 : Real.exp ((C_pack + max 0 (Real.log Λ)) * (L : ℝ)) ≤ Real.exp ((C_cap - 1) * (L : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hB, hL_ge1, hC_H0_ge1])
      have htwo : 2 * Real.exp ((C_cap - 1) * (L : ℝ)) ≤ Real.exp (C_cap * (L : ℝ)) := by
        have h2e : (2 : ℝ) ≤ Real.exp (L : ℝ) := by linarith [Real.add_one_le_exp (L : ℝ), hL_ge1]
        calc 2 * Real.exp ((C_cap - 1) * (L : ℝ))
            ≤ Real.exp (L : ℝ) * Real.exp ((C_cap - 1) * (L : ℝ)) :=
              mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
          _ = Real.exp (C_cap * (L : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      linarith only [hsum1, he1, he2, htwo]
    calc (S.card : ℝ) * C_susp * H_fin = C_susp * ((S.card : ℝ) * H_fin) := by ring
      _ ≤ C_cap * Real.exp (Real.exp (C_cap * (L : ℝ))) :=
          mul_le_mul hCsusp_le hprod_le (by positivity) (by linarith only [hC_cap_ge1])
  -- Passage back to the interior (identical to `analytic_tubes` with exponent 1!)
  obtain ⟨K_col, hK_col_top, hcol_ev⟩ := Collar.collar_loss hΩ
  obtain ⟨a₀, ha₀, hcol_ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hcol_ev)
  let L₀ : ℕ := max 2 (Nat.ceil a₀⁻¹ + 1)
  let C : ℝ := max (8 * C_cap) (max (K_col.toReal * (2 + D) + 1)
    ((L₀ : ℝ) * (liouville Ω).real univ + 1))
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith only [hC_cap_ge1]) (le_max_left _ _)
  have h8C : 8 * C_cap ≤ C := le_max_left _ _
  have hCcap_leC : C_cap ≤ C := by linarith only [h8C, hC_cap_ge1]
  have hcol_C : K_col.toReal * (2 + D) ≤ C := by
    have := (le_max_left (K_col.toReal * (2 + D) + 1) ((L₀ : ℝ) * (liouville Ω).real univ + 1)).trans
      (le_max_right (8 * C_cap) _)
    linarith only [this]
  have hL0_C : (L₀ : ℝ) * (liouville Ω).real univ ≤ C := by
    have := (le_max_right (K_col.toReal * (2 + D) + 1) ((L₀ : ℝ) * (liouville Ω).real univ + 1)).trans
      (le_max_right (8 * C_cap) _)
    linarith only [this]
  have hlog_18 : Tendsto (fun t : ℝ => Real.log t * t ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht.le, div_eq_mul_inv]
  have hlog_14 : Tendsto (fun t : ℝ => Real.log t * t ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht.le, div_eq_mul_inv]
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_gt_atTop (2 : ℝ),
    hlog_14.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlog_18.eventually (gt_mem_nhds (show (0 : ℝ) < M_bd / (6 * (1 + D)) by positivity))]
    with t ht2 h14 h18
  have ht_pos : 0 < t := by linarith only [ht2]
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith only [ht2])
  intro L hL
  have hL2 : 2 ≤ L := hL.1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  by_cases hLbig : L₀ ≤ L
  · let a : ℝ := (L : ℝ)⁻¹
    have ha_pos : 0 < a := inv_pos.mpr hL_pos
    have ha_lt : a < a₀ := by
      have h1 : a₀⁻¹ < (L : ℝ) := by
        have h2 : Nat.ceil a₀⁻¹ + 1 ≤ L := le_trans (le_max_right 2 _) hLbig
        have h3 : a₀⁻¹ ≤ (Nat.ceil a₀⁻¹ : ℝ) := Nat.le_ceil _
        have h4 : ((Nat.ceil a₀⁻¹ + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2
        push_cast at h4; linarith only [h3, h4]
      rw [show a = (L : ℝ)⁻¹ from rfl, inv_lt_comm₀ hL_pos ha₀]; exact h1
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    have hcol := (hcol_ball (by simpa [Real.dist_eq, abs_of_pos ha_pos] using ha_lt) ha_pos).2 (-D) (L : ℝ)
    let E : Set (State d) := Collar.visits Ω (-D) (L : ℝ) a
    refine ⟨E, ?_, fun q hq => ?_⟩
    · have h1 : liouville Ω E ≤ ENNReal.ofReal (K_col.toReal * (2 + D) / (L : ℝ)) := by
        refine hcol.2.trans ?_
        have hKeq : K_col = ENNReal.ofReal K_col.toReal := (ENNReal.ofReal_toReal hK_col_top).symm
        have hpos_int : 0 ≤ (L : ℝ) + a - -D := by linarith only [hL_pos, ha_pos, hD_pos]
        conv_lhs => rw [hKeq]
        rw [← ENNReal.ofReal_pow ha_pos.le, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg hpos_int)]
        apply ENNReal.ofReal_le_ofReal
        have hsum_le : ((L : ℝ) + a - -D) * a ^ 2 ≤ (2 + D) / (L : ℝ) := by
          dsimp only [a]
          have ha1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_ge1
          have hnum : (L : ℝ) + (L : ℝ)⁻¹ + D ≤ (2 + D) * (L : ℝ) := by nlinarith only [hL_ge1, ha1, hD_pos]
          have heq : ((L : ℝ) + (L : ℝ)⁻¹ - -D) * ((L : ℝ)⁻¹) ^ 2 =
              ((L : ℝ) + (L : ℝ)⁻¹ + D) / ((L : ℝ) ^ 2) := by field_simp [hL_pos.ne']; ring
          rw [heq, div_le_div_iff₀ (pow_pos hL_pos 2) hL_pos]
          nlinarith only [hnum, hL_pos]
        calc K_col.toReal * ((L : ℝ) + a - -D) * a ^ 2
            = K_col.toReal * (((L : ℝ) + a - -D) * a ^ 2) := by ring
          _ ≤ K_col.toReal * ((2 + D) / (L : ℝ)) := mul_le_mul_of_nonneg_left hsum_le ENNReal.toReal_nonneg
          _ = K_col.toReal * (2 + D) / (L : ℝ) := by ring
      rw [measureReal_def]
      have h2 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal (by positivity))
      exact h2.trans (div_le_div_of_nonneg_right hcol_C hL_pos.le)
    · set ε := t ^ (-(1 / 4 : ℝ))
      have hε_pos : 0 < ε := Real.rpow_pos_of_pos ht_pos _
      let η : ℝ := 3 * (1 + D) * (L : ℝ) * ε
      have hη_pos : 0 < η := by positivity
      have hε_le : ε ≤ (2 * (L : ℝ))⁻¹ := by
        have hLε : (L : ℝ) * ε < 1 / 2 := (mul_le_mul_of_nonneg_right hL.2 hε_pos.le).trans_lt h14
        rw [← one_div, le_div_iff₀ (by positivity)]; linarith only [hLε]
      have hη_small : η ≤ (M_bd / 2) * t ^ (-(1 / 8 : ℝ)) := by
        have hpow : t ^ (-(1 / 4 : ℝ)) = t ^ (-(1 / 8 : ℝ)) * t ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_add ht_pos]; congr 1; norm_num
        have h1 : (L : ℝ) * t ^ (-(1 / 8 : ℝ)) < M_bd / (6 * (1 + D)) :=
          (mul_le_mul_of_nonneg_right hL.2 (Real.rpow_pos_of_pos ht_pos _).le).trans_lt h18
        have h2 : 3 * (1 + D) * ((L : ℝ) * t ^ (-(1 / 8 : ℝ))) ≤ M_bd / 2 := by
          have := mul_le_mul_of_nonneg_left h1.le (by positivity : 0 ≤ 3 * (1 + D))
          have hrhs : 3 * (1 + D) * (M_bd / (6 * (1 + D))) = M_bd / 2 := by
            field_simp [show (1 + D) ≠ 0 by linarith]; ring
          linarith only [this, hrhs]
        calc η = (3 * (1 + D) * ((L : ℝ) * t ^ (-(1 / 8 : ℝ)))) * t ^ (-(1 / 8 : ℝ)) := by
              dsimp only [η, ε]; rw [hpow]; ring
          _ ≤ (M_bd / 2) * t ^ (-(1 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos ht_pos _).le
      have ht18_le1 : t ^ (-(1 / 8 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [ht2]) (by norm_num)
      have hη_ltM : η < M_bd := by
        have h1 : (M_bd / 2) * t ^ (-(1 / 8 : ℝ)) ≤ M_bd / 2 :=
          mul_le_of_le_one_right (by linarith only [hM_bd]) ht18_le1
        linarith only [hη_small, h1, hM_bd]
      have hlog_ge : (1 / 8 : ℝ) * Real.log t ≤ Real.log (M_bd / η) := by
        have hdiv : t ^ (1 / 8 : ℝ) ≤ M_bd / η := by
          rw [le_div_iff₀ hη_pos]
          calc t ^ (1 / 8 : ℝ) * η ≤ t ^ (1 / 8 : ℝ) * ((M_bd / 2) * t ^ (-(1 / 8 : ℝ))) :=
                mul_le_mul_of_nonneg_left hη_small (Real.rpow_pos_of_pos ht_pos _).le
            _ = (M_bd / 2) * (t ^ (1 / 8 : ℝ) * t ^ (-(1 / 8 : ℝ))) := by ring
            _ = M_bd / 2 := by rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, mul_one]
            _ ≤ M_bd := by linarith only [hM_bd]
        calc (1 / 8 : ℝ) * Real.log t = Real.log (t ^ (1 / 8 : ℝ)) := (Real.log_rpow ht_pos _).symm
          _ ≤ Real.log (M_bd / η) := Real.log_le_log (Real.rpow_pos_of_pos ht_pos _) hdiv
      have hcap_mono : Real.exp (-K₀ * (L : ℝ)) ≤ (L : ℝ)⁻¹ := by
        have h1 : (L : ℝ) ≤ Real.exp (K₀ * (L : ℝ)) := by
          have : (L : ℝ) ≤ K₀ * (L : ℝ) := le_mul_of_one_le_left hL_pos.le hK₀
          linarith [Real.add_one_le_exp (K₀ * (L : ℝ))]
        rw [show -K₀ * (L : ℝ) = -(K₀ * (L : ℝ)) by ring, Real.exp_neg]
        exact inv_anti₀ hL_pos h1
      have hsub_cap : nearSection Ω L ε q \ E ⊆
          {z : State d | ∃ w ∈ Cap Ω (Real.exp (-K₀ * (L : ℝ))),
            ∃ τ ∈ Ioo (0 : ℝ) D, z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧
            ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} := fun z hz => by
        obtain ⟨w₀, hw₀_cap, τ₀, hτ₀, hz1, hz2, hdisp⟩ :=
          backward_projection_small_displacement hΩ hconv hD_pos hD_lt (by omega) hq.1 hq.2 hε_le hz
        exact ⟨w₀, ⟨hw₀_cap.1, hw₀_cap.2.1, hcap_mono.trans hw₀_cap.2.2⟩, τ₀, hτ₀, hz1, hz2, hdisp⟩
      have hmeas_enn := (measure_mono hsub_cap).trans (hcap_bd L q hL2 hq.2 hq.1 hη_pos hη_ltM)
      rw [measureReal_def]
      have hlog_Mη_pos : 0 < Real.log (M_bd / η) := Real.log_pos ((one_lt_div hη_pos).mpr hη_ltM)
      have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_enn).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
      refine hreal.trans ?_
      have hexp_mono : Real.exp (Real.exp (C_cap * (L : ℝ))) ≤ Real.exp (Real.exp (C * (L : ℝ))) :=
        Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCcap_leC hL_pos.le))
      calc C_cap * Real.exp (Real.exp (C_cap * (L : ℝ))) / Real.log (M_bd / η)
          ≤ C_cap * Real.exp (Real.exp (C_cap * (L : ℝ))) / ((1 / 8 : ℝ) * Real.log t) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_ge
        _ = (8 * C_cap) * Real.exp (Real.exp (C_cap * (L : ℝ))) / Real.log t := by ring
        _ ≤ C * Real.exp (Real.exp (C * (L : ℝ))) / Real.log t := by
            apply div_le_div_of_nonneg_right _ hlogt_pos.le
            exact mul_le_mul h8C hexp_mono (Real.exp_pos _).le hC_pos.le
  · have hLlt : (L : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast (le_of_not_ge hLbig)
    refine ⟨Set.univ, ?_, fun _ _ => ?_⟩
    · rw [le_div_iff₀ hL_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_right hLlt (measureReal_nonneg (μ := liouville Ω) (s := univ))).trans hL0_C
    · rw [sdiff_univ, measureReal_empty]; positivity

set_option maxHeartbeats 1200000 in
/-- Single-exponential convex algebraic return-tube bounds (`eq:alglog`, `main.tex:3345-3388`)
derived from linear-exponent complex neighborhood extension + `ConvexAlgebraicAdditiveValency Ω`
via ADDITIVE spanning-tree propagation (`H_{k+1} = H_k + Δ_q`), completely independent of `[PW]`! -/
theorem convex_algebraic_tubes_of_linear_ext {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    (hlin : ∀ (cd : ComplexBoundaryData d Ω) {K₀ : ℝ}, 0 < K₀ →
      ∃ (C_ext M_bd : ℝ), 1 ≤ C_ext ∧ 1 ≤ M_bd ∧
        ∀ (L q : ℕ), 1 ≤ L → q ≤ L →
          ∀ {w₀ : V d × V d}, Inward Ω w₀ → Real.exp (-K₀ * (L : ℝ)) ≤ inc Ω w₀ →
          ∀ {U : Set ℂ} {y v : ℂ → CV d}, IsOpen U →
            DifferentiableOn ℂ y U → DifferentiableOn ℂ v U →
            (∀ z ∈ U, cd.rC (y z) = 0) →
            (∀ z ∈ U, ‖y z - r2c w₀.1‖ < Real.exp (-C_ext * (L : ℝ))) →
            (∀ z ∈ U, ‖v z - r2c w₀.2‖ < Real.exp (-C_ext * (L : ℝ))) →
            ∃ y_q v_q : ℂ → CV d,
              DifferentiableOn ℂ y_q U ∧ DifferentiableOn ℂ v_q U ∧
              (∀ z ∈ U, ‖y_q z - y z‖ ≤ M_bd ∧ ‖v_q z - v z‖ ≤ M_bd) ∧
              (∀ z ∈ U, ∀ w : V d × V d, Inward Ω w →
                y z = r2c w.1 → v z = r2c w.2 →
                y_q z = r2c (billiardIter Ω q w).1 ∧ v_q z = r2c (billiardIter Ω q w).2))
    (hval : ConvexAlgebraicAdditiveValency Ω) :
    ConvexAlgebraicTubes Ω := by
  have hd : 2 ≤ d := hΩ.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨RΩ, hRΩ⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
  let R_tot : ℝ := max 1 RΩ
  have hR_tot : 1 ≤ R_tot := le_max_left _ _
  have hΩR : Ω ⊆ closedBall (0 : V d) R_tot := hRΩ.trans (closedBall_subset_closedBall (le_max_right _ _))
  let D : ℝ := max 1 (2 * RΩ) + 1
  have hD_pos : 0 < D := by dsimp only [D]; linarith [le_max_left (1 : ℝ) (2 * RΩ)]
  have hD_lt : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ < D := fun x hx y hy => by
    have hcl : closure Ω ⊆ closedBall (0 : V d) RΩ := closure_minimal hRΩ isClosed_closedBall
    have h1 : ‖x‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hx
    have h2 : ‖y‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hy
    exact (norm_sub_le x y).trans_lt (by dsimp only [D]; linarith [le_max_right (1 : ℝ) (2 * RΩ)])
  obtain ⟨cd⟩ := exists_complex_boundary_data hΩ hana
  obtain ⟨δ_ch, C_ch, hδ_ch, hδ_ch1, hC_ch, hcharts⟩ := exists_uniform_boundary_charts hΩ cd
  obtain ⟨M_at, p_a, ch, hatlas⟩ := exists_finite_boundary_atlas hΩ cd hδ_ch hcharts
  obtain ⟨c_sub, r_cap, hc_sub, hc_sub_le, hr_cap, hsubball⟩ := cap_ball_subball hΩ cd hδ_ch hδ_ch1
  obtain ⟨K₀, c_w, hK₀, hc_w, hwitness⟩ := grazing_witness hΩ hconv hana
  obtain ⟨C_ext, M_bd, hC_ext, hM_bd, hext⟩ := hlin cd (K₀ := K₀) (by linarith)
  obtain ⟨C_val, hC_val, hadd⟩ := hval cd hδ_ch hM_bd hext
  have hMabs : |M_bd| = M_bd := abs_of_pos (by linarith only [hM_bd])
  let m : ℕ := 2 * (d - 1)
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (V m) := inferInstance
  let L_inc : ℝ := 2 * Real.sqrt d * cd.M_c + 2
  have hL_inc_pos : 0 < L_inc := by dsimp only [L_inc]; have := cd.hM_c; positivity
  let C_rad : ℝ := C_ext + K₀ + max 0 (Real.log C_ch) + max 0 (Real.log (4 * L_inc)) +
    max 0 (Real.log (128 / δ_ch)) + max 0 (Real.log (1 / r_cap)) +
    max 0 (Real.log (16 / cd.δ_c)) + 4
  have hC_rad_ge1 : 1 ≤ C_rad := by
    dsimp only [C_rad]
    have := le_max_left (0 : ℝ) (Real.log C_ch)
    have := le_max_left (0 : ℝ) (Real.log (4 * L_inc))
    have := le_max_left (0 : ℝ) (Real.log (128 / δ_ch))
    have := le_max_left (0 : ℝ) (Real.log (1 / r_cap))
    have := le_max_left (0 : ℝ) (Real.log (16 / cd.δ_c))
    linarith only [hC_ext, hK₀, ‹0 ≤ max 0 (Real.log C_ch)›, ‹0 ≤ max 0 (Real.log (4 * L_inc))›,
      ‹0 ≤ max 0 (Real.log (128 / δ_ch))›, ‹0 ≤ max 0 (Real.log (1 / r_cap))›,
      ‹0 ≤ max 0 (Real.log (16 / cd.δ_c))›]
  let K_Φ : ℝ := 3 + 2 * D + 12 * (d : ℝ)
  let V₁ : ℝ := (volume (ball (0 : V m) 1)).toReal
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let C_susp : ℝ := (d : ℝ) * K_Φ ^ (d + (d - 1)) * D * (V₁ + 1) + 1
  have hC_susp_ge1 : 1 ≤ C_susp := by
    have hnn : 0 ≤ (d : ℝ) * K_Φ ^ (d + (d - 1)) * D * (V₁ + 1) := by dsimp only [K_Φ]; positivity
    dsimp only [C_susp]; linarith only [hnn]
  let C_pack : ℝ := max 1 (2 * (d : ℝ) * (max 0 (Real.log (64 * (R_tot + 1))) + C_rad) + 1)
  have hC_pack_ge1 : 1 ≤ C_pack := le_max_left _ _
  let C_H0 : ℝ := K₀ + max 0 (Real.log (Real.sqrt d * M_bd / c_w)) + 2
  have hC_H0_ge1 : 1 ≤ C_H0 := by
    dsimp only [C_H0]; linarith only [hK₀, le_max_left (0 : ℝ) (Real.log (Real.sqrt d * M_bd / c_w))]
  let C_sub : ℝ := (32 / c_sub) ^ m + 2
  have hC_sub_ge2 : 2 ≤ C_sub := by dsimp only [C_sub]; linarith [show 0 ≤ (32 / c_sub) ^ m by positivity]
  let C_cap : ℝ := max 1 (C_susp + 2 * C_pack + C_H0 + Real.log C_val + Real.log C_sub + 10)
  have hC_cap_ge1 : 1 ≤ C_cap := le_max_left _ _
  have hcap_bd : ∀ (L q : ℕ), 2 ≤ L → q ≤ L → 1 ≤ q →
      ∀ {η : ℝ}, 0 < η → η < M_bd →
        liouville Ω {z : State d | ∃ w ∈ Cap Ω (Real.exp (-K₀ * (L : ℝ))),
          ∃ τ ∈ Ioo (0 : ℝ) D, z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧
          ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} ≤
        ENNReal.ofReal (C_cap * Real.exp (C_cap * (L : ℝ)) / Real.log (M_bd / η)) := by
    intro L q hL2 hqL hq1 η hη hηM
    have hL1 : 1 ≤ L := by omega
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    let b_L : ℝ := Real.exp (-K₀ * (L : ℝ))
    let ϱ_L : ℝ := Real.exp (-C_rad * (L : ℝ))
    let r_sep : ℝ := ϱ_L / 32
    have hbL_pos : 0 < b_L := Real.exp_pos _
    have hbL_le4 : b_L ≤ 1 / 4 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [he1, this]
      have h1 : Real.exp (-K₀ * (L : ℝ)) ≤ Real.exp (-2) :=
        Real.exp_le_exp.mpr (by nlinarith only [hK₀, hL_ge2])
      rw [Real.exp_neg] at h1
      have h2 : (Real.exp 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he2
      linarith only [h1, h2]
    have hbL_lt1 : b_L < 1 := by linarith only [hbL_le4]
    have hϱ_pos : 0 < ϱ_L := Real.exp_pos _
    have hr_sep_pos : 0 < r_sep := by dsimp only [r_sep]; positivity
    have hexp_le_of_log : ∀ {A X : ℝ}, 0 < X → max 0 (Real.log X) ≤ A → Real.exp (-A) ≤ X⁻¹ := fun {A X} hX hA => by
      have h1 : Real.log X ≤ A := (le_max_right 0 (Real.log X)).trans hA
      calc Real.exp (-A) ≤ Real.exp (-Real.log X) := Real.exp_le_exp.mpr (by linarith)
        _ = X⁻¹ := by rw [Real.exp_neg, Real.exp_log hX]
    have hCrad_mul : ∀ a : ℝ, 0 ≤ a → a ≤ C_rad → a ≤ C_rad * (L : ℝ) := fun a _ hle =>
      hle.trans (le_mul_of_one_le_right (by linarith only [hC_rad_ge1]) hL_ge1)
    have hϱ_eq : ϱ_L = Real.exp (-(C_rad * (L : ℝ))) := by dsimp only [ϱ_L]; congr 1; ring
    have hϱ_δ128 : ϱ_L ≤ δ_ch / 128 := by
      have h1 := hexp_le_of_log (A := C_rad * (L : ℝ)) (X := 128 / δ_ch) (by positivity)
        (hCrad_mul _ (le_max_left _ _) (by
          dsimp only [C_rad]
          have := le_max_left (0 : ℝ) (Real.log C_ch)
          have := le_max_left (0 : ℝ) (Real.log (4 * L_inc))
          have := le_max_left (0 : ℝ) (Real.log (1 / r_cap))
          have := le_max_left (0 : ℝ) (Real.log (16 / cd.δ_c))
          linarith only [hC_ext, hK₀, ‹0 ≤ max 0 (Real.log C_ch)›, ‹0 ≤ max 0 (Real.log (4 * L_inc))›,
            ‹0 ≤ max 0 (Real.log (1 / r_cap))›, ‹0 ≤ max 0 (Real.log (16 / cd.δ_c))›]))
      rw [inv_div] at h1; rw [hϱ_eq]; exact h1
    have hϱ_rcap : ϱ_L ≤ r_cap := by
      have h1 := hexp_le_of_log (A := C_rad * (L : ℝ)) (X := 1 / r_cap) (by positivity)
        (hCrad_mul _ (le_max_left _ _) (by
          dsimp only [C_rad]
          have := le_max_left (0 : ℝ) (Real.log C_ch)
          have := le_max_left (0 : ℝ) (Real.log (4 * L_inc))
          have := le_max_left (0 : ℝ) (Real.log (128 / δ_ch))
          have := le_max_left (0 : ℝ) (Real.log (16 / cd.δ_c))
          linarith only [hC_ext, hK₀, ‹0 ≤ max 0 (Real.log C_ch)›, ‹0 ≤ max 0 (Real.log (4 * L_inc))›,
            ‹0 ≤ max 0 (Real.log (128 / δ_ch))›, ‹0 ≤ max 0 (Real.log (16 / cd.δ_c))›]))
      rw [one_div, inv_inv] at h1; rw [hϱ_eq]; exact h1
    have hϱ_cd : 8 * ϱ_L < cd.δ_c := by
      have h1 := hexp_le_of_log (A := C_rad * (L : ℝ)) (X := 16 / cd.δ_c) (by have := cd.hδ_c; positivity)
        (hCrad_mul _ (le_max_left _ _) (by
          dsimp only [C_rad]
          have := le_max_left (0 : ℝ) (Real.log C_ch)
          have := le_max_left (0 : ℝ) (Real.log (4 * L_inc))
          have := le_max_left (0 : ℝ) (Real.log (128 / δ_ch))
          have := le_max_left (0 : ℝ) (Real.log (1 / r_cap))
          linarith only [hC_ext, hK₀, ‹0 ≤ max 0 (Real.log C_ch)›, ‹0 ≤ max 0 (Real.log (4 * L_inc))›,
            ‹0 ≤ max 0 (Real.log (128 / δ_ch))›, ‹0 ≤ max 0 (Real.log (1 / r_cap))›]))
      rw [inv_div] at h1; rw [hϱ_eq]; linarith only [h1, cd.hδ_c]
    have hϱ_ext : C_ch * ϱ_L < Real.exp (-C_ext * (L : ℝ)) := by
      have h1 : Real.log C_ch + (-C_rad * (L : ℝ)) < -C_ext * (L : ℝ) := by
        have hlogC : Real.log C_ch ≤ max 0 (Real.log C_ch) := le_max_right _ _
        have hdiff : C_ext + max 0 (Real.log C_ch) + 1 ≤ C_rad := by
          dsimp only [C_rad]
          have := le_max_left (0 : ℝ) (Real.log (4 * L_inc))
          have := le_max_left (0 : ℝ) (Real.log (128 / δ_ch))
          have := le_max_left (0 : ℝ) (Real.log (1 / r_cap))
          have := le_max_left (0 : ℝ) (Real.log (16 / cd.δ_c))
          linarith only [hK₀, ‹0 ≤ max 0 (Real.log (4 * L_inc))›, ‹0 ≤ max 0 (Real.log (128 / δ_ch))›,
            ‹0 ≤ max 0 (Real.log (1 / r_cap))›, ‹0 ≤ max 0 (Real.log (16 / cd.δ_c))›]
        have hm1 : (max 0 (Real.log C_ch) + 1) ≤ (max 0 (Real.log C_ch) + 1) * (L : ℝ) :=
          le_mul_of_one_le_right (by linarith only [le_max_left (0 : ℝ) (Real.log C_ch)]) hL_ge1
        nlinarith only [hlogC, hdiff, hm1, hL_ge1]
      calc C_ch * ϱ_L = Real.exp (Real.log C_ch) * Real.exp (-C_rad * (L : ℝ)) := by
            rw [Real.exp_log (by linarith only [hC_ch])]
        _ = Real.exp (Real.log C_ch + (-C_rad * (L : ℝ))) := (Real.exp_add _ _).symm
        _ < Real.exp (-C_ext * (L : ℝ)) := Real.exp_lt_exp.mpr h1
    have hϱ_inc : 4 * L_inc * ϱ_L ≤ b_L := by
      have hlogL : Real.log (4 * L_inc) ≤ max 0 (Real.log (4 * L_inc)) := le_max_right _ _
      have hdiff : K₀ + max 0 (Real.log (4 * L_inc)) + 1 ≤ C_rad := by
        dsimp only [C_rad]
        have := le_max_left (0 : ℝ) (Real.log C_ch)
        have := le_max_left (0 : ℝ) (Real.log (128 / δ_ch))
        have := le_max_left (0 : ℝ) (Real.log (1 / r_cap))
        have := le_max_left (0 : ℝ) (Real.log (16 / cd.δ_c))
        linarith only [hC_ext, ‹0 ≤ max 0 (Real.log C_ch)›, ‹0 ≤ max 0 (Real.log (128 / δ_ch))›,
          ‹0 ≤ max 0 (Real.log (1 / r_cap))›, ‹0 ≤ max 0 (Real.log (16 / cd.δ_c))›]
      have h1 : Real.log (4 * L_inc) + (-C_rad * (L : ℝ)) ≤ -K₀ * (L : ℝ) := by
        have hm1 : max 0 (Real.log (4 * L_inc)) ≤ max 0 (Real.log (4 * L_inc)) * (L : ℝ) :=
          le_mul_of_one_le_right (le_max_left _ _) hL_ge1
        nlinarith only [hlogL, hdiff, hm1, hL_ge1]
      calc 4 * L_inc * ϱ_L = Real.exp (Real.log (4 * L_inc)) * Real.exp (-C_rad * (L : ℝ)) := by
            rw [Real.exp_log (by positivity)]
        _ = Real.exp (Real.log (4 * L_inc) + (-C_rad * (L : ℝ))) := (Real.exp_add _ _).symm
        _ ≤ b_L := Real.exp_le_exp.mpr h1
    have hr_sep_le1 : r_sep ≤ 1 := by dsimp only [r_sep]; linarith only [hϱ_δ128, hδ_ch1]
    obtain ⟨w_star, hw_inw, hw_inc, hw_disp⟩ := hwitness L hL1
    have hw_cap : w_star ∈ Cap Ω b_L := ⟨hw_inw.1, hw_inw.2.1, hw_inc.symm.le⟩
    obtain ⟨S, hwS, hS_cap, _, hS_cov, hS_card⟩ :=
      exists_maximal_net hΩ hR_tot hΩR hr_sep_pos hr_sep_le1 hw_cap
    let H₀ : ℝ := C_H0 * (L : ℝ)
    have hH₀_ge1 : 1 ≤ H₀ := by dsimp only [H₀]; nlinarith only [hC_H0_ge1, hL_ge1]
    have hw_coord : ∃ i : Fin d, Real.exp (-H₀) ≤ |((billiardIter Ω q w_star).1 - w_star.1) i| / M_bd := by
      have hdisp := hw_disp q hq1 hqL
      have hex : ∃ i : Fin d, c_w * b_L / Real.sqrt d ≤ |((billiardIter Ω q w_star).1 - w_star.1) i| := by
        by_contra hall
        push Not at hall
        have hsq : ‖(billiardIter Ω q w_star).1 - w_star.1‖ ^ 2 < (c_w * b_L) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hlt : ∑ i : Fin d, ‖((billiardIter Ω q w_star).1 - w_star.1) i‖ ^ 2 <
              ∑ _i : Fin d, (c_w * b_L / Real.sqrt d) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i _ => by
              rw [Real.norm_eq_abs]
              exact pow_lt_pow_left₀ (hall i) (abs_nonneg _) (by decide)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
            Real.sq_sqrt (Nat.cast_nonneg d), mul_div_cancel₀ _ hd_pos.ne'] at hlt
          exact hlt
        nlinarith [norm_nonneg ((billiardIter Ω q w_star).1 - w_star.1), mul_pos hc_w hbL_pos, hdisp]
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, le_trans ?_ ((div_le_div_iff_of_pos_right (by linarith only [hM_bd])).mpr hi)⟩
      have hrew : c_w * b_L / Real.sqrt d / M_bd = (Real.sqrt d * M_bd / c_w)⁻¹ * b_L := by
        field_simp [hc_w.ne', show M_bd ≠ 0 by linarith, show Real.sqrt d ≠ 0 by positivity]
      rw [hrew]
      have hlog : Real.exp (-(max 0 (Real.log (Real.sqrt d * M_bd / c_w)))) ≤ (Real.sqrt d * M_bd / c_w)⁻¹ :=
        hexp_le_of_log (by positivity) le_rfl
      calc Real.exp (-H₀)
          ≤ Real.exp (-(max 0 (Real.log (Real.sqrt d * M_bd / c_w))) + (-K₀ * (L : ℝ))) := by
            apply Real.exp_le_exp.mpr; dsimp only [H₀, C_H0]
            have h1 : max 0 (Real.log (Real.sqrt d * M_bd / c_w)) ≤
                max 0 (Real.log (Real.sqrt d * M_bd / c_w)) * (L : ℝ) :=
              le_mul_of_one_le_right (le_max_left _ _) hL_ge1
            nlinarith only [h1, hL_ge1]
        _ = Real.exp (-(max 0 (Real.log (Real.sqrt d * M_bd / c_w)))) * b_L := Real.exp_add _ _
        _ ≤ (Real.sqrt d * M_bd / c_w)⁻¹ * b_L := mul_le_mul_of_nonneg_right hlog hbL_pos.le
    -- ADDITIVE propagation along `reachNet S w_star r_sep k`: `H_{k+1} = H_k + Δ_q`!
    let Δ_q : ℝ := (32 / c_sub) ^ m * C_val ^ q + 1
    have hΔ_pos : 0 < Δ_q := by dsimp only [Δ_q]; positivity
    have hprop : ∀ k : ℕ, ∀ s ∈ reachNet S w_star r_sep k,
        ∃ w_s ∈ Cap Ω b_L, dist w_s s < ϱ_L / 16 ∧
          ∃ i : Fin d, Real.exp (-(H₀ + (k : ℝ) * Δ_q)) ≤ |((billiardIter Ω q w_s).1 - w_s.1) i| / M_bd := by
      intro k
      induction k with
      | zero =>
        intro s hs
        rw [reachNet, Finset.mem_singleton] at hs; rw [hs]
        obtain ⟨i, hi⟩ := hw_coord
        exact ⟨w_star, hw_cap, by rw [dist_self]; positivity, i, by simpa using hi⟩
      | succ k ih =>
        intro s hs
        rcases Finset.mem_union.mp hs with hs_old | hs_new
        · obtain ⟨w_s, hw_c, hw_d, i, hi⟩ := ih s hs_old
          refine ⟨w_s, hw_c, hw_d, i, le_trans ?_ hi⟩
          apply Real.exp_le_exp.mpr
          push_cast; nlinarith only [hΔ_pos]
        · obtain ⟨hsS, s', hs'R, hdss'⟩ := Finset.mem_filter.mp hs_new
          obtain ⟨w', hw'_cap, hw'_dist, i, hi⟩ := ih s' hs'R
          obtain ⟨a, ha⟩ := hatlas s' (hS_cap s' (reachNet_subset hwS r_sep k hs'R)).1
            (hS_cap s' (reachNet_subset hwS r_sep k hs'R)).2.1
          have hw'_pa : dist w' (p_a a) < δ_ch / 32 := by
            calc dist w' (p_a a) ≤ dist w' s' + dist s' (p_a a) := dist_triangle _ _ _
              _ < ϱ_L / 16 + δ_ch / 64 := add_lt_add hw'_dist ha
              _ ≤ δ_ch / 32 := by linarith only [hϱ_δ128, hδ_ch]
          have hs_pa : dist s (p_a a) < δ_ch / 32 := by
            calc dist s (p_a a) ≤ dist s s' + dist s' (p_a a) := dist_triangle _ _ _
              _ < 2 * r_sep + δ_ch / 64 := add_lt_add hdss' ha
              _ ≤ δ_ch / 32 := by dsimp only [r_sep]; linarith only [hϱ_δ128, hδ_ch]
          obtain ⟨x', hx'_2, hx'_eq⟩ := (ch a).surj w' hw'_cap.1 hw'_cap.2.1 (by linarith only [hw'_pa, hδ_ch])
          obtain ⟨x, hx_2, hx_eq⟩ := (ch a).surj s (hS_cap s hsS).1 (hS_cap s hsS).2.1 (by linarith only [hs_pa, hδ_ch])
          have hx'_16 : x' ∈ ball (0 : V m) (δ_ch / 16) := by
            rw [mem_ball, dist_eq_norm, sub_zero]
            have hlo := (ch a).lip_lo x' (ball_subset_ball (by linarith only [hδ_ch]) hx'_2) 0 (mem_ball_self hδ_ch)
            rw [hx'_eq, (ch a).map_zero, sub_zero] at hlo; linarith only [hlo, hw'_pa]
          have hx_16 : x ∈ ball (0 : V m) (δ_ch / 16) := by
            rw [mem_ball, dist_eq_norm, sub_zero]
            have hlo := (ch a).lip_lo x (ball_subset_ball (by linarith only [hδ_ch]) hx_2) 0 (mem_ball_self hδ_ch)
            rw [hx_eq, (ch a).map_zero, sub_zero] at hlo; linarith only [hlo, hs_pa]
          have hxx' : ‖x - x'‖ < ϱ_L / 4 := by
            have hlo := (ch a).lip_lo x (ball_subset_ball (by linarith only [hδ_ch]) hx_2)
              x' (ball_subset_ball (by linarith only [hδ_ch]) hx'_2)
            rw [hx_eq, hx'_eq] at hlo
            have hdsw : dist s w' < ϱ_L / 8 := by
              calc dist s w' ≤ dist s s' + dist s' w' := dist_triangle _ _ _
                _ < 2 * r_sep + ϱ_L / 16 := add_lt_add hdss' (by rw [dist_comm]; exact hw'_dist)
                _ = ϱ_L / 8 := by dsimp only [r_sep]; ring
            linarith only [hlo, hdsw]
          have hHk_ge1 : 1 ≤ H₀ + (k : ℝ) * Δ_q := by
            have : 0 ≤ (k : ℝ) * Δ_q := by positivity
            linarith only [hH₀_ge1, this]
          have hlint := (hadd (ch a) hL1 hqL hϱ_pos (by linarith only [hϱ_δ128, hδ_ch]) hϱ_cd
            hϱ_ext hϱ_inc hHk_ge1 hx'_16 (by rw [hx'_eq]; exact hw'_cap) i (by rw [hx'_eq]; exact hi)).2
          obtain ⟨x₁, hx₁_sub⟩ := hsubball (ch a) hbL_pos hbL_le4 hx_16 (by rw [hx_eq]; exact hS_cap s hsS)
            (r := ϱ_L / 32) (by positivity) (le_min (by linarith only [hϱ_δ128, hδ_ch]) (by linarith only [hϱ_rcap, hϱ_pos]))
          have hB1_sub : ball x₁ (c_sub * (ϱ_L / 32)) ⊆ ball x' ϱ_L := fun y hy => by
            have hyx : ‖y - x‖ < ϱ_L / 32 := by simpa [mem_ball, dist_eq_norm] using (hx₁_sub hy).1
            rw [mem_ball, dist_eq_norm]
            calc ‖y - x'‖ ≤ ‖y - x‖ + ‖x - x'‖ := by simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - x')
              _ < ϱ_L / 32 + ϱ_L / 4 := add_lt_add hyx hxx'
              _ < ϱ_L := by linarith only [hϱ_pos]
          obtain ⟨y₁, hy₁_in, hy₁_val⟩ := subball_witness_of_additive_log hm_pos hϱ_pos (by positivity)
            (by linarith only [hHk_ge1]) (by positivity) hB1_sub hlint
          have hratio : ϱ_L / (c_sub * (ϱ_L / 32)) = 32 / c_sub := by field_simp [hϱ_pos.ne', hc_sub.ne']
          rw [hratio] at hy₁_val
          have hy₁_in2 : y₁ ∈ ball x' (2 * ϱ_L) := ball_subset_ball (by linarith only [hϱ_pos]) (hB1_sub hy₁_in)
          dsimp only [chartDispCoord] at hy₁_val
          rw [indicator_of_mem hy₁_in2, abs_div, hMabs] at hy₁_val
          have hy₁_x : ‖y₁ - x‖ < ϱ_L / 32 := by simpa [mem_ball, dist_eq_norm] using (hx₁_sub hy₁_in).1
          have hdist_y1 : dist ((ch a).Ψ y₁) s < ϱ_L / 16 := by
            have hy₁_ch : y₁ ∈ ball (0 : V m) δ_ch := by
              rw [mem_ball, dist_eq_norm, sub_zero]
              have hxn : ‖x‖ < δ_ch / 16 := by simpa [mem_ball, dist_eq_norm] using hx_16
              calc ‖y₁‖ ≤ ‖y₁ - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y₁ - x) x
                _ < ϱ_L / 32 + δ_ch / 16 := add_lt_add hy₁_x hxn
                _ ≤ δ_ch := by linarith only [hϱ_δ128, hδ_ch]
            have hhi := (ch a).lip_hi y₁ hy₁_ch x (ball_subset_ball (by linarith only [hδ_ch]) hx_2)
            rw [hx_eq] at hhi; linarith only [hhi, hy₁_x]
          refine ⟨(ch a).Ψ y₁, (hx₁_sub hy₁_in).2, hdist_y1, i, ?_⟩
          have hsum_eq : H₀ + (k : ℝ) * Δ_q + ((32 / c_sub) ^ m * C_val ^ q + 1) =
              H₀ + ((k + 1 : ℕ) : ℝ) * Δ_q := by dsimp only [Δ_q]; push_cast; ring
          rwa [hsum_eq] at hy₁_val
    have hreach_all : reachNet S w_star r_sep S.card = S :=
      reachNet_complete hΩ hconv hbL_pos hbL_lt1 hr_sep_pos hwS hS_cap hS_cov
    let H_fin : ℝ := H₀ + (S.card : ℝ) * Δ_q
    have hH_fin_ge1 : 1 ≤ H_fin := by
      have : 0 ≤ (S.card : ℝ) * Δ_q := by positivity
      dsimp only [H_fin]; linarith only [hH₀_ge1, this]
    have hcover_piece : ∀ s ∈ S,
        ∃ (a : Fin M_at) (x_s : V m) (i : Fin d),
          (∀ z : State d, (∃ w ∈ Cap Ω b_L, dist w s < r_sep ∧ ∃ τ ∈ Ioo (0 : ℝ) D,
            z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧ ‖(billiardIter Ω q w).1 - w.1‖ ≤ η) →
            z ∈ chartSusp (ch a) D {y ∈ ball x_s ϱ_L | |chartDispCoord (ch a) q i M_bd x_s ϱ_L y| ≤ η / M_bd}) ∧
          liouville Ω (chartSusp (ch a) D
            {y ∈ ball x_s ϱ_L | |chartDispCoord (ch a) q i M_bd x_s ϱ_L y| ≤ η / M_bd}) ≤
            ENNReal.ofReal (C_susp * (H_fin + C_val ^ q) / Real.log (M_bd / η)) := by
      intro s hsS
      have hsR : s ∈ reachNet S w_star r_sep S.card := hreach_all.symm ▸ hsS
      obtain ⟨w_s, hws_cap, hws_dist, i, hi⟩ := hprop S.card s hsR
      obtain ⟨a, ha⟩ := hatlas s (hS_cap s hsS).1 (hS_cap s hsS).2.1
      have hws_pa : dist w_s (p_a a) < δ_ch / 32 := by
        calc dist w_s (p_a a) ≤ dist w_s s + dist s (p_a a) := dist_triangle _ _ _
          _ < ϱ_L / 16 + δ_ch / 64 := add_lt_add hws_dist ha
          _ ≤ δ_ch / 32 := by linarith only [hϱ_δ128, hδ_ch]
      obtain ⟨x_s, hxs_2, hxs_eq⟩ := (ch a).surj w_s hws_cap.1 hws_cap.2.1 (by linarith only [hws_pa, hδ_ch])
      have hxs_16 : x_s ∈ ball (0 : V m) (δ_ch / 16) := by
        rw [mem_ball, dist_eq_norm, sub_zero]
        have hlo := (ch a).lip_lo x_s (ball_subset_ball (by linarith only [hδ_ch]) hxs_2) 0 (mem_ball_self hδ_ch)
        rw [hxs_eq, (ch a).map_zero, sub_zero] at hlo; linarith only [hlo, hws_pa]
      refine ⟨a, x_s, i, ?_, ?_⟩
      · rintro z ⟨w, hw_cap, hws, τ, hτ, hz1, hz2, hdisp⟩
        have hw_pa : dist w (p_a a) < δ_ch / 32 := by
          calc dist w (p_a a) ≤ dist w s + dist s (p_a a) := dist_triangle _ _ _
            _ < r_sep + δ_ch / 64 := add_lt_add hws ha
            _ ≤ δ_ch / 32 := by dsimp only [r_sep]; linarith only [hϱ_δ128, hδ_ch]
        obtain ⟨y, hy_2, hy_eq⟩ := (ch a).surj w hw_cap.1 hw_cap.2.1 (by linarith only [hw_pa, hδ_ch])
        have hy_ball : y ∈ ball x_s ϱ_L := by
          rw [mem_ball, dist_eq_norm]
          have hlo := (ch a).lip_lo y (ball_subset_ball (by linarith only [hδ_ch]) hy_2)
            x_s (ball_subset_ball (by linarith only [hδ_ch]) hxs_2)
          rw [hy_eq, hxs_eq] at hlo
          have hdw : dist w w_s < ϱ_L / 8 := by
            calc dist w w_s ≤ dist w s + dist s w_s := dist_triangle _ _ _
              _ < r_sep + ϱ_L / 16 := add_lt_add hws (by rw [dist_comm]; exact hws_dist)
              _ < ϱ_L / 8 := by dsimp only [r_sep]; linarith only [hϱ_pos]
          linarith only [hlo, hdw, hϱ_pos]
        have hy_ball2 : y ∈ ball x_s (2 * ϱ_L) := ball_subset_ball (by linarith only [hϱ_pos]) hy_ball
        have hval_le : |chartDispCoord (ch a) q i M_bd x_s ϱ_L y| ≤ η / M_bd := by
          dsimp only [chartDispCoord]
          rw [indicator_of_mem hy_ball2, hy_eq, abs_div, hMabs]
          have hcoord : |((billiardIter Ω q w).1 - w.1) i| ≤ ‖(billiardIter Ω q w).1 - w.1‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((billiardIter Ω q w).1 - w.1) i
          exact (div_le_div_iff_of_pos_right (by linarith only [hM_bd])).mpr (hcoord.trans hdisp)
        exact ⟨y, ⟨⟨hy_ball, hval_le⟩, ball_subset_ball (by linarith only [hδ_ch]) hy_2⟩, τ, hτ,
          by rw [hy_eq]; exact hz1, by rw [hy_eq]; exact hz2⟩
      · obtain ⟨hg_meas, hlint⟩ := hadd (ch a) hL1 hqL hϱ_pos (by linarith only [hϱ_δ128, hδ_ch]) hϱ_cd
          hϱ_ext hϱ_inc hH_fin_ge1 hxs_16 (by rw [hxs_eq]; exact hws_cap) i (by rw [hxs_eq]; exact hi)
        have hmark := markov_sublevel_of_additive_log (by linarith only [hH_fin_ge1]) (by positivity)
          hη hηM hg_meas hlint
        have hsusp := liouville_chartSusp_le hΩ (ch a) hD_pos
          {y ∈ ball x_s ϱ_L | |chartDispCoord (ch a) q i M_bd x_s ϱ_L y| ≤ η / M_bd}
        have hdim : Module.finrank ℝ (V m) = m := finrank_euclideanSpace_fin
        have hvol_le : volume (ball x_s ϱ_L) ≤ ENNReal.ofReal (V₁ + 1) := by
          rw [Measure.addHaar_ball volume x_s hϱ_pos.le, hdim]
          have hϱ_le1 : ϱ_L ^ m ≤ 1 := pow_le_one₀ hϱ_pos.le (by linarith only [hϱ_δ128, hδ_ch1])
          have hfin : volume (ball (0 : V m) 1) ≠ ⊤ := measure_ball_lt_top.ne
          calc ENNReal.ofReal (ϱ_L ^ m) * volume (ball (0 : V m) 1)
              ≤ 1 * volume (ball (0 : V m) 1) := mul_le_mul_left (ENNReal.ofReal_le_one.mpr hϱ_le1) _
            _ = ENNReal.ofReal V₁ := by rw [one_mul, ENNReal.ofReal_toReal hfin]
            _ ≤ ENNReal.ofReal (V₁ + 1) := ENNReal.ofReal_le_ofReal (by linarith)
        have hlog_pos : 0 < Real.log (M_bd / η) := Real.log_pos ((one_lt_div hη).mpr hηM)
        refine hsusp.trans ?_
        refine (mul_le_mul_right (hmark.trans (mul_le_mul_right hvol_le _)) _).trans ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hrearr : (d : ℝ) * K_Φ ^ (d + (d - 1)) * D *
              ((H_fin + C_val ^ q) / Real.log (M_bd / η)) * (V₁ + 1) =
            ((d : ℝ) * K_Φ ^ (d + (d - 1)) * D * (V₁ + 1)) * (H_fin + C_val ^ q) /
              Real.log (M_bd / η) := by ring
        rw [hrearr]
        apply div_le_div_of_nonneg_right _ hlog_pos.le
        exact mul_le_mul_of_nonneg_right (by dsimp only [C_susp]; linarith) (by positivity)
    have hlog_pos : 0 < Real.log (M_bd / η) := Real.log_pos ((one_lt_div hη).mpr hηM)
    have hsub_union : {z : State d | ∃ w ∈ Cap Ω b_L, ∃ τ ∈ Ioo (0 : ℝ) D,
          z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧ ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} ⊆
        ⋃ s ∈ S, {z : State d | ∃ w ∈ Cap Ω b_L, dist w s < r_sep ∧ ∃ τ ∈ Ioo (0 : ℝ) D,
          z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧ ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} := by
      rintro z ⟨w, hw_cap, τ, hτ, hz1, hz2, hdisp⟩
      obtain ⟨s, hsS, hds⟩ := hS_cov w hw_cap
      exact mem_biUnion hsS ⟨w, hw_cap, hds, τ, hτ, hz1, hz2, hdisp⟩
    have htot_meas : liouville Ω {z : State d | ∃ w ∈ Cap Ω b_L, ∃ τ ∈ Ioo (0 : ℝ) D,
          z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧ ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} ≤
        ENNReal.ofReal ((S.card : ℝ) * C_susp * (H_fin + C_val ^ q) / Real.log (M_bd / η)) := by
      have h1 := (measure_mono (μ := liouville Ω) hsub_union).trans (measure_biUnion_finset_le S _)
      have h2 : ∑ s ∈ S, liouville Ω {z : State d | ∃ w ∈ Cap Ω b_L, dist w s < r_sep ∧ ∃ τ ∈ Ioo (0 : ℝ) D,
            z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧ ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} ≤
          ∑ _s ∈ S, ENNReal.ofReal (C_susp * (H_fin + C_val ^ q) / Real.log (M_bd / η)) := by
        refine Finset.sum_le_sum fun s hsS => ?_
        obtain ⟨a, x_s, i, hsub_s, hbd_s⟩ := hcover_piece s hsS
        exact (measure_mono (fun z hz => hsub_s z hz)).trans hbd_s
      refine (h1.trans h2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      ring_nf; exact le_rfl
    refine htot_meas.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hlog_pos.le))
    have hScard_exp : (S.card : ℝ) ≤ Real.exp (C_pack * (L : ℝ)) := by
      have hinv : r_sep⁻¹ = 32 * Real.exp (C_rad * (L : ℝ)) := by
        dsimp only [r_sep, ϱ_L]
        rw [div_eq_mul_inv, mul_inv, inv_inv, show -C_rad * (L : ℝ) = -(C_rad * (L : ℝ)) by ring, Real.exp_neg, inv_inv, mul_comm]
      have hbase : 2 * (R_tot + 1) / r_sep ≤
          Real.exp ((max 0 (Real.log (64 * (R_tot + 1))) + C_rad) * (L : ℝ)) := by
        rw [div_eq_mul_inv, hinv]
        have hrew : 2 * (R_tot + 1) * (32 * Real.exp (C_rad * (L : ℝ))) =
            (64 * (R_tot + 1)) * Real.exp (C_rad * (L : ℝ)) := by ring
        rw [hrew]
        have hlog1 : 64 * (R_tot + 1) ≤ Real.exp (max 0 (Real.log (64 * (R_tot + 1))) * (L : ℝ)) := by
          have h1 : Real.log (64 * (R_tot + 1)) ≤ max 0 (Real.log (64 * (R_tot + 1))) * (L : ℝ) :=
            (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) hL_ge1)
          calc 64 * (R_tot + 1) = Real.exp (Real.log (64 * (R_tot + 1))) := (Real.exp_log (by positivity)).symm
            _ ≤ Real.exp (max 0 (Real.log (64 * (R_tot + 1))) * (L : ℝ)) := Real.exp_le_exp.mpr h1
        calc (64 * (R_tot + 1)) * Real.exp (C_rad * (L : ℝ))
            ≤ Real.exp (max 0 (Real.log (64 * (R_tot + 1))) * (L : ℝ)) * Real.exp (C_rad * (L : ℝ)) :=
              mul_le_mul_of_nonneg_right hlog1 (Real.exp_pos _).le
          _ = Real.exp ((max 0 (Real.log (64 * (R_tot + 1))) + C_rad) * (L : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
      calc (S.card : ℝ) ≤ ((R_tot + 1) / (r_sep / 2)) ^ (2 * d) := hS_card
        _ = (2 * (R_tot + 1) / r_sep) ^ (2 * d) := by congr 1; ring
        _ ≤ (Real.exp ((max 0 (Real.log (64 * (R_tot + 1))) + C_rad) * (L : ℝ))) ^ (2 * d) :=
            pow_le_pow_left₀ (by positivity) hbase (2 * d)
        _ = Real.exp (((2 * d : ℕ) : ℝ) * ((max 0 (Real.log (64 * (R_tot + 1))) + C_rad) * (L : ℝ))) := by
            rw [← Real.exp_natCast_mul]
        _ ≤ Real.exp (C_pack * (L : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have h1 : 2 * (d : ℝ) * (max 0 (Real.log (64 * (R_tot + 1))) + C_rad) ≤ C_pack :=
              le_trans (by linarith) (le_max_right 1 _)
            push_cast; nlinarith only [h1, hL_ge1]
    -- SINGLE-EXPONENTIAL bound: `S.card * (H_fin + C_val ^ q) ≤ exp (C_cap * L)`!
    have hCval_pow : C_val ^ q ≤ Real.exp (Real.log C_val * (L : ℝ)) := by
      have h1 : C_val ^ q ≤ C_val ^ L := pow_le_pow_right₀ (by linarith) hqL
      have h2 : C_val ^ L = Real.exp ((L : ℝ) * Real.log C_val) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
      rw [h2, mul_comm] at h1; exact h1
    have hΔ_le : Δ_q ≤ Real.exp ((Real.log C_sub + Real.log C_val) * (L : ℝ)) := by
      have h1 : Δ_q ≤ C_sub * C_val ^ q := by
        have hq1_val : (1 : ℝ) ≤ C_val ^ q := one_le_pow₀ (by linarith)
        dsimp only [Δ_q, C_sub]; nlinarith [show 0 ≤ (32 / c_sub) ^ m by positivity]
      have hCsub_exp : C_sub ≤ Real.exp (Real.log C_sub * (L : ℝ)) := by
        have hlog0 : 0 ≤ Real.log C_sub := Real.log_nonneg (by linarith)
        calc C_sub = Real.exp (Real.log C_sub) := (Real.exp_log (by linarith)).symm
          _ ≤ Real.exp (Real.log C_sub * (L : ℝ)) :=
              Real.exp_le_exp.mpr (le_mul_of_one_le_right hlog0 hL_ge1)
      calc Δ_q ≤ C_sub * C_val ^ q := h1
        _ ≤ Real.exp (Real.log C_sub * (L : ℝ)) * Real.exp (Real.log C_val * (L : ℝ)) :=
            mul_le_mul hCsub_exp hCval_pow (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((Real.log C_sub + Real.log C_val) * (L : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hH0_le : H₀ ≤ Real.exp (C_H0 * (L : ℝ)) := by
      calc H₀ = C_H0 * (L : ℝ) := rfl
        _ ≤ Real.exp (C_H0 * (L : ℝ)) := by linarith [Real.add_one_le_exp (C_H0 * (L : ℝ))]
    have hlog_val_nn : 0 ≤ Real.log C_val := Real.log_nonneg (by linarith)
    have hlog_sub_nn : 0 ≤ Real.log C_sub := Real.log_nonneg (by linarith)
    have hCsusp_le : C_susp ≤ C_cap := by
      have : C_susp + 2 * C_pack + C_H0 + Real.log C_val + Real.log C_sub + 10 ≤ C_cap := le_max_right _ _
      linarith only [this, hC_pack_ge1, hC_H0_ge1, hlog_val_nn, hlog_sub_nn]
    have hScard_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨w_star, hwS⟩
    have hprod_le : (S.card : ℝ) * (H_fin + C_val ^ q) ≤ Real.exp (C_cap * (L : ℝ)) := by
      have hterm_all : H_fin + C_val ^ q ≤
          3 * Real.exp ((C_pack + C_H0 + Real.log C_sub + Real.log C_val) * (L : ℝ)) := by
        have h1 : H₀ ≤ Real.exp ((C_pack + C_H0 + Real.log C_sub + Real.log C_val) * (L : ℝ)) :=
          hH0_le.trans (Real.exp_le_exp.mpr (by nlinarith [hC_pack_ge1, hlog_sub_nn, hlog_val_nn, hL_ge1]))
        have h2 : (S.card : ℝ) * Δ_q ≤
            Real.exp ((C_pack + C_H0 + Real.log C_sub + Real.log C_val) * (L : ℝ)) := by
          calc (S.card : ℝ) * Δ_q
              ≤ Real.exp (C_pack * (L : ℝ)) * Real.exp ((Real.log C_sub + Real.log C_val) * (L : ℝ)) :=
                mul_le_mul hScard_exp hΔ_le hΔ_pos.le (Real.exp_pos _).le
            _ = Real.exp ((C_pack + Real.log C_sub + Real.log C_val) * (L : ℝ)) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp ((C_pack + C_H0 + Real.log C_sub + Real.log C_val) * (L : ℝ)) :=
                Real.exp_le_exp.mpr (by nlinarith [hC_H0_ge1, hL_ge1])
        have h3 : C_val ^ q ≤ Real.exp ((C_pack + C_H0 + Real.log C_sub + Real.log C_val) * (L : ℝ)) :=
          hCval_pow.trans (Real.exp_le_exp.mpr (by nlinarith [hC_pack_ge1, hC_H0_ge1, hlog_sub_nn, hL_ge1]))
        dsimp only [H_fin]; linarith only [h1, h2, h3]
      have h3e : (3 : ℝ) ≤ Real.exp (2 * (L : ℝ)) := by linarith [Real.add_one_le_exp (2 * (L : ℝ)), hL_ge1]
      have hB : 2 * C_pack + C_H0 + Real.log C_sub + Real.log C_val + 2 ≤ C_cap := by
        have : C_susp + 2 * C_pack + C_H0 + Real.log C_val + Real.log C_sub + 10 ≤ C_cap := le_max_right _ _
        linarith only [this, hC_susp_ge1]
      calc (S.card : ℝ) * (H_fin + C_val ^ q)
          ≤ Real.exp (C_pack * (L : ℝ)) *
              (3 * Real.exp ((C_pack + C_H0 + Real.log C_sub + Real.log C_val) * (L : ℝ))) :=
            mul_le_mul hScard_exp hterm_all (by positivity) (Real.exp_pos _).le
        _ ≤ Real.exp (C_pack * (L : ℝ)) *
              (Real.exp (2 * (L : ℝ)) * Real.exp ((C_pack + C_H0 + Real.log C_sub + Real.log C_val) * (L : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3e (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp ((2 * C_pack + C_H0 + Real.log C_sub + Real.log C_val + 2) * (L : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (C_cap * (L : ℝ)) := Real.exp_le_exp.mpr (by nlinarith only [hB, hL_ge1])
    calc (S.card : ℝ) * C_susp * (H_fin + C_val ^ q) = C_susp * ((S.card : ℝ) * (H_fin + C_val ^ q)) := by ring
      _ ≤ C_cap * Real.exp (C_cap * (L : ℝ)) :=
          mul_le_mul hCsusp_le hprod_le (by positivity) (by linarith only [hC_cap_ge1])
  -- Passage back to the interior (identical to `analytic_tubes_sharp_of_linear_ext`, single exponential!)
  obtain ⟨K_col, hK_col_top, hcol_ev⟩ := Collar.collar_loss hΩ
  obtain ⟨a₀, ha₀, hcol_ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hcol_ev)
  let L₀ : ℕ := max 2 (Nat.ceil a₀⁻¹ + 1)
  let C : ℝ := max (8 * C_cap) (max (K_col.toReal * (2 + D) + 1)
    ((L₀ : ℝ) * (liouville Ω).real univ + 1))
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith only [hC_cap_ge1]) (le_max_left _ _)
  have h8C : 8 * C_cap ≤ C := le_max_left _ _
  have hCcap_leC : C_cap ≤ C := by linarith only [h8C, hC_cap_ge1]
  have hcol_C : K_col.toReal * (2 + D) ≤ C := by
    have := (le_max_left (K_col.toReal * (2 + D) + 1) ((L₀ : ℝ) * (liouville Ω).real univ + 1)).trans
      (le_max_right (8 * C_cap) _)
    linarith only [this]
  have hL0_C : (L₀ : ℝ) * (liouville Ω).real univ ≤ C := by
    have := (le_max_right (K_col.toReal * (2 + D) + 1) ((L₀ : ℝ) * (liouville Ω).real univ + 1)).trans
      (le_max_right (8 * C_cap) _)
    linarith only [this]
  have hlog_18 : Tendsto (fun t : ℝ => Real.log t * t ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht.le, div_eq_mul_inv]
  have hlog_14 : Tendsto (fun t : ℝ => Real.log t * t ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht.le, div_eq_mul_inv]
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_gt_atTop (2 : ℝ),
    hlog_14.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlog_18.eventually (gt_mem_nhds (show (0 : ℝ) < M_bd / (6 * (1 + D)) by positivity))]
    with t ht2 h14 h18
  have ht_pos : 0 < t := by linarith only [ht2]
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith only [ht2])
  intro L hL
  have hL2 : 2 ≤ L := hL.1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  by_cases hLbig : L₀ ≤ L
  · let a : ℝ := (L : ℝ)⁻¹
    have ha_pos : 0 < a := inv_pos.mpr hL_pos
    have ha_lt : a < a₀ := by
      have h1 : a₀⁻¹ < (L : ℝ) := by
        have h2 : Nat.ceil a₀⁻¹ + 1 ≤ L := le_trans (le_max_right 2 _) hLbig
        have h3 : a₀⁻¹ ≤ (Nat.ceil a₀⁻¹ : ℝ) := Nat.le_ceil _
        have h4 : ((Nat.ceil a₀⁻¹ + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2
        push_cast at h4; linarith only [h3, h4]
      rw [show a = (L : ℝ)⁻¹ from rfl, inv_lt_comm₀ hL_pos ha₀]; exact h1
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    have hcol := (hcol_ball (by simpa [Real.dist_eq, abs_of_pos ha_pos] using ha_lt) ha_pos).2 (-D) (L : ℝ)
    let E : Set (State d) := Collar.visits Ω (-D) (L : ℝ) a
    refine ⟨E, ?_, fun q hq => ?_⟩
    · have h1 : liouville Ω E ≤ ENNReal.ofReal (K_col.toReal * (2 + D) / (L : ℝ)) := by
        refine hcol.2.trans ?_
        have hKeq : K_col = ENNReal.ofReal K_col.toReal := (ENNReal.ofReal_toReal hK_col_top).symm
        have hpos_int : 0 ≤ (L : ℝ) + a - -D := by linarith only [hL_pos, ha_pos, hD_pos]
        conv_lhs => rw [hKeq]
        rw [← ENNReal.ofReal_pow ha_pos.le, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg hpos_int)]
        apply ENNReal.ofReal_le_ofReal
        have hsum_le : ((L : ℝ) + a - -D) * a ^ 2 ≤ (2 + D) / (L : ℝ) := by
          dsimp only [a]
          have ha1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_ge1
          have hnum : (L : ℝ) + (L : ℝ)⁻¹ + D ≤ (2 + D) * (L : ℝ) := by nlinarith only [hL_ge1, ha1, hD_pos]
          have heq : ((L : ℝ) + (L : ℝ)⁻¹ - -D) * ((L : ℝ)⁻¹) ^ 2 =
              ((L : ℝ) + (L : ℝ)⁻¹ + D) / ((L : ℝ) ^ 2) := by field_simp [hL_pos.ne']; ring
          rw [heq, div_le_div_iff₀ (pow_pos hL_pos 2) hL_pos]
          nlinarith only [hnum, hL_pos]
        calc K_col.toReal * ((L : ℝ) + a - -D) * a ^ 2
            = K_col.toReal * (((L : ℝ) + a - -D) * a ^ 2) := by ring
          _ ≤ K_col.toReal * ((2 + D) / (L : ℝ)) := mul_le_mul_of_nonneg_left hsum_le ENNReal.toReal_nonneg
          _ = K_col.toReal * (2 + D) / (L : ℝ) := by ring
      rw [measureReal_def]
      have h2 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal (by positivity))
      exact h2.trans (div_le_div_of_nonneg_right hcol_C hL_pos.le)
    · set ε := t ^ (-(1 / 4 : ℝ))
      have hε_pos : 0 < ε := Real.rpow_pos_of_pos ht_pos _
      let η : ℝ := 3 * (1 + D) * (L : ℝ) * ε
      have hη_pos : 0 < η := by positivity
      have hε_le : ε ≤ (2 * (L : ℝ))⁻¹ := by
        have hLε : (L : ℝ) * ε < 1 / 2 := (mul_le_mul_of_nonneg_right hL.2 hε_pos.le).trans_lt h14
        rw [← one_div, le_div_iff₀ (by positivity)]; linarith only [hLε]
      have hη_small : η ≤ (M_bd / 2) * t ^ (-(1 / 8 : ℝ)) := by
        have hpow : t ^ (-(1 / 4 : ℝ)) = t ^ (-(1 / 8 : ℝ)) * t ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_add ht_pos]; congr 1; norm_num
        have h1 : (L : ℝ) * t ^ (-(1 / 8 : ℝ)) < M_bd / (6 * (1 + D)) :=
          (mul_le_mul_of_nonneg_right hL.2 (Real.rpow_pos_of_pos ht_pos _).le).trans_lt h18
        have h2 : 3 * (1 + D) * ((L : ℝ) * t ^ (-(1 / 8 : ℝ))) ≤ M_bd / 2 := by
          have := mul_le_mul_of_nonneg_left h1.le (by positivity : 0 ≤ 3 * (1 + D))
          have hrhs : 3 * (1 + D) * (M_bd / (6 * (1 + D))) = M_bd / 2 := by
            field_simp [show (1 + D) ≠ 0 by linarith]; ring
          linarith only [this, hrhs]
        calc η = (3 * (1 + D) * ((L : ℝ) * t ^ (-(1 / 8 : ℝ)))) * t ^ (-(1 / 8 : ℝ)) := by
              dsimp only [η, ε]; rw [hpow]; ring
          _ ≤ (M_bd / 2) * t ^ (-(1 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos ht_pos _).le
      have ht18_le1 : t ^ (-(1 / 8 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [ht2]) (by norm_num)
      have hη_ltM : η < M_bd := by
        have h1 : (M_bd / 2) * t ^ (-(1 / 8 : ℝ)) ≤ M_bd / 2 :=
          mul_le_of_le_one_right (by linarith only [hM_bd]) ht18_le1
        linarith only [hη_small, h1, hM_bd]
      have hlog_ge : (1 / 8 : ℝ) * Real.log t ≤ Real.log (M_bd / η) := by
        have hdiv : t ^ (1 / 8 : ℝ) ≤ M_bd / η := by
          rw [le_div_iff₀ hη_pos]
          calc t ^ (1 / 8 : ℝ) * η ≤ t ^ (1 / 8 : ℝ) * ((M_bd / 2) * t ^ (-(1 / 8 : ℝ))) :=
                mul_le_mul_of_nonneg_left hη_small (Real.rpow_pos_of_pos ht_pos _).le
            _ = (M_bd / 2) * (t ^ (1 / 8 : ℝ) * t ^ (-(1 / 8 : ℝ))) := by ring
            _ = M_bd / 2 := by rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, mul_one]
            _ ≤ M_bd := by linarith only [hM_bd]
        calc (1 / 8 : ℝ) * Real.log t = Real.log (t ^ (1 / 8 : ℝ)) := (Real.log_rpow ht_pos _).symm
          _ ≤ Real.log (M_bd / η) := Real.log_le_log (Real.rpow_pos_of_pos ht_pos _) hdiv
      have hcap_mono : Real.exp (-K₀ * (L : ℝ)) ≤ (L : ℝ)⁻¹ := by
        have h1 : (L : ℝ) ≤ Real.exp (K₀ * (L : ℝ)) := by
          have : (L : ℝ) ≤ K₀ * (L : ℝ) := le_mul_of_one_le_left hL_pos.le hK₀
          linarith [Real.add_one_le_exp (K₀ * (L : ℝ))]
        rw [show -K₀ * (L : ℝ) = -(K₀ * (L : ℝ)) by ring, Real.exp_neg]
        exact inv_anti₀ hL_pos h1
      have hsub_cap : nearSection Ω L ε q \ E ⊆
          {z : State d | ∃ w ∈ Cap Ω (Real.exp (-K₀ * (L : ℝ))),
            ∃ τ ∈ Ioo (0 : ℝ) D, z.1 = w.1 + τ • w.2 ∧ z.2.val = w.2 ∧
            ‖(billiardIter Ω q w).1 - w.1‖ ≤ η} := fun z hz => by
        obtain ⟨w₀, hw₀_cap, τ₀, hτ₀, hz1, hz2, hdisp⟩ :=
          backward_projection_small_displacement hΩ hconv hD_pos hD_lt (by omega) hq.1 hq.2 hε_le hz
        exact ⟨w₀, ⟨hw₀_cap.1, hw₀_cap.2.1, hcap_mono.trans hw₀_cap.2.2⟩, τ₀, hτ₀, hz1, hz2, hdisp⟩
      have hmeas_enn := (measure_mono hsub_cap).trans (hcap_bd L q hL2 hq.2 hq.1 hη_pos hη_ltM)
      rw [measureReal_def]
      have hlog_Mη_pos : 0 < Real.log (M_bd / η) := Real.log_pos ((one_lt_div hη_pos).mpr hη_ltM)
      have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_enn).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
      refine hreal.trans ?_
      have hexp_mono : Real.exp (C_cap * (L : ℝ)) ≤ Real.exp (C * (L : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCcap_leC hL_pos.le)
      calc C_cap * Real.exp (C_cap * (L : ℝ)) / Real.log (M_bd / η)
          ≤ C_cap * Real.exp (C_cap * (L : ℝ)) / ((1 / 8 : ℝ) * Real.log t) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_ge
        _ = (8 * C_cap) * Real.exp (C_cap * (L : ℝ)) / Real.log t := by ring
        _ ≤ C * Real.exp (C * (L : ℝ)) / Real.log t := by
            apply div_le_div_of_nonneg_right _ hlogt_pos.le
            exact mul_le_mul h8C hexp_mono (Real.exp_pos _).le hC_pos.le
  · have hLlt : (L : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast (le_of_not_ge hLbig)
    refine ⟨Set.univ, ?_, fun _ _ => ?_⟩
    · rw [le_div_iff₀ hL_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_right hLlt (measureReal_nonneg (μ := liouville Ω) (s := univ))).trans hL0_C
    · rw [sdiff_univ, measureReal_empty]; positivity

end Analytic
end Weyl
