module
public import TwoTermWeylLawLean.R9Ivrii.InfinitePatch

/-! ## An all-period table theorem for infinite-rank graphs and plane patches -/

public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal MeasureTheory
open scoped Topology ContDiff ENNReal
namespace Ivrii

variable {n q : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}

theorem ranked_flat_return (h : Domain ∞ Ω) (hq : 0 < q) (hz : z ∈ fixed Ω q)
    (hflat : ¬∃ k, Detected Ω q z k) :
    ∃ A : Ivrii.Formal.Path n, Valid q A ∧ IdentityOnLines q A (identityMotion n) ∧
      0 < constantCoeff (action q A (identityMotion n)) ∧ RecordsQuadrics Ω z q A ∧
      ∀ i < q, InfinitePatch Ω (pos ((B Ω)^[i+1] z)) → InfiniteJets (A.graph i) (A.p (i+1)) := by
  obtain ⟨U,p,x,hp,hx,rfl⟩ := h.section_chart hz.1.1
  obtain ⟨v,hv⟩ := hp.formal_full h hx
  have hd := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)
  have hs := hp.section_near hx
  obtain ⟨A,hA,hP,hD,hT,hg'⟩ := ranked_orbit_valid h hd hs hz.1 v hv hq
  have hd' := (orbitChart_smooth h hd hs hz.1 q le_rfl).1
  have he : ∀ k, iteratedFDeriv ℝ k (fun y => orbitChart Ω p q y - p y) x = 0 :=
    undetected_flat h hp hx hz hflat
  have hU : A.u q = A.u 0 := by
    rw [hD]
    exact vectorTaylor_flat v (Ball.direction _) hd' hd he
  have hX : A.p q = A.p 0 := by
    rw [hP]
    exact vectorTaylor_flat v (Ball.location _) hd' hd he
  have hi : IdentityOnLines q A (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using hU,0,by simp [hX]⟩
  refine ⟨A,hA,hi,cyclic_positive hA hq hU hX hT,?_,
    fun i hle hg => hA.infinite_at hle (hg' i hle hg)⟩
  intro i hle Q e hpatch
  obtain ⟨hc',hm⟩ := orbitChart_smooth h hd hs hz.1 (i+1) hle
  have hf := pos_smooth.contDiffAt.comp x hc'
  obtain ⟨hv',hg⟩ := hpatch.lift (P := pos ∘ orbitChart Ω p (i+1)) (x := x) v hf
    (hm.mono fun _ hy => hy.1)
  apply quadric_incidence hA hle
  · rw [hP]
    exact hv'
  · rw [hP]
    exact hg

theorem detected_infinite_interior (hd : 1 ≤ n) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω (q+1))
    (hf : ∀ i, 0 < i → i < q → InfinitePatch Ω (pos ((B Ω)^[i+1] z)) ∨
      PlanePatch Ω (pos ((B Ω)^[i+1] z))) : ∃ r, Detected Ω (q+1) z r := by
  by_contra hflat
  obtain ⟨A,hA,hi,ha,hm,hj⟩ := ranked_flat_return h (Nat.succ_pos q) hz hflat
  have he := formal_infinite_interior hd hA hi (fun i h0 hle => by
    have hl : i < q+1 := hle.trans (Nat.lt_succ_self q)
    exact (hf i h0 hle).imp (hj i hl) (hm.plane hl))
  rw [he,map_zero] at ha
  exact (lt_irrefl _) ha

theorem finite_order_infinite_patches (hd : 1 ≤ n) (h : Domain ∞ Ω)
    (hc : ∀ y ∈ frontier Ω, InfinitePatch Ω y ∨ PlanePatch Ω y) : FiniteOrder Ω := by
  rintro (_|q) hq z hz
  · omega
  apply detected_infinite_interior hd h hz
  intro i _ hi
  have hr : Regular Ω (i+1) z := ⟨hz.1.1,fun j hj => hz.1.2 j (by omega)⟩
  exact hc _ (hr.section h).1

theorem infinite_patch_table (hd : 1 ≤ n) (h : Domain ∞ Ω)
    (hc : ∀ y ∈ frontier Ω, InfinitePatch Ω y ∨ PlanePatch Ω y) :
    FiniteOrder Ω ∧ IvriiNull Ω ∧ flowMeasure Ω (exceptional Ω) = 0 ∧
    Covered (2*(n+1)-3) (sectionSpace Ω) (periodic Ω) ∧
    Covered (2*(n+1)-2) (phase Ω) (periodicFlow Ω) ∧
    dimH (periodic Ω) ≤ ((2*(n+1)-3 : ℕ) : ℝ≥0∞) ∧
    dimH (periodicFlow Ω) ≤ ((2*(n+1)-2 : ℕ) : ℝ≥0∞) := by
  have hf := finite_order_infinite_patches hd h hc
  have hd' : 2 ≤ n+1 := by omega
  exact ⟨hf,hf.nullity hd',exceptional_null hd' h,hf.section_cover h,hf.flow_cover hd' h,
    hf.dimensions hd'⟩

end Ivrii
