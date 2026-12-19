module
public import TwoTermWeylLawLean.R9Ivrii.QuadricTaylor
public import TwoTermWeylLawLean.R9Ivrii.PeriodThree

/-! ## Finite return order for physical quadratic boundary patches

The initial point can lie on an arbitrary smooth patch. All the
intermediate contacts lie on a common regular quadratic hypersurface. -/

public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal MeasureTheory
open scoped Topology ContDiff ENNReal
namespace Ivrii

variable {n q : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)} {Q : Quadric n} {e : Axes n}

theorem detected_quadric_prefix (hn : 1 ≤ n) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω (q+1))
    (hc : ∀ i < q, QuadricPatch Ω Q e (pos ((B Ω)^[i+1] z))) :
    ∃ k, Detected Ω (q+1) z k := by
  by_contra hflat
  obtain ⟨U,p,x,hp,hx,rfl⟩ := h.section_chart hz.1.1
  obtain ⟨v,hv⟩ := hp.formal_full h hx
  have hd := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)
  have hs := hp.section_near hx
  obtain ⟨A,hA,hP,hD,hT⟩ := orbit_valid h hd hs hz.1 v hv (Nat.succ_pos q)
  have hd' := (orbitChart_smooth h hd hs hz.1 (q+1) le_rfl).1
  have he : ∀ k, iteratedFDeriv ℝ k (fun y => orbitChart Ω p (q+1) y - p y) x = 0 :=
    undetected_flat h hp hx hz hflat
  have hU : A.u (q+1) = A.u 0 := by
    rw [hD]
    exact vectorTaylor_flat v (Ball.direction _) hd' hd he
  have hX : A.p (q+1) = A.p 0 := by
    rw [hP]
    exact vectorTaylor_flat v (Ball.location _) hd' hd he
  have hi : IdentityOnLines (q+1) A (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using hU,0,by simp [hX]⟩
  have hw : Q.Word e A q := by
    intro i hle
    have hi' : i+1 < q+1 := by omega
    obtain ⟨hc',hm⟩ := orbitChart_smooth h hd hs hz.1 (i+1) hi'.le
    have hf := pos_smooth.contDiffAt.comp x hc'
    have hpatch : QuadricPatch Ω Q e ((pos ∘ orbitChart Ω p (i+1)) x) := hc i hle
    obtain ⟨hv',hg⟩ := hpatch.lift (P := pos ∘ orbitChart Ω p (i+1)) (x := x) v hf
      (hm.mono fun _ hy => hy.1)
    apply quadric_incidence hA (by omega)
    · rw [hP]
      exact hv'
    · rw [hP]
      exact hg
  have hpos := cyclic_positive hA (Nat.succ_pos q) hU hX hT
  rw [formal_quadric_then_any hn hA hi hw,map_zero] at hpos
  exact (lt_irrefl _) hpos

theorem finite_order_quadric (hd : 1 ≤ n) (h : Domain ∞ Ω)
    (hc : ∀ y ∈ frontier Ω, QuadricPatch Ω Q e y) : FiniteOrder Ω := by
  rintro (_|q) hq z hz
  · omega
  apply detected_quadric_prefix (Q := Q) (e := e) hd h hz
  intro i hi
  have hr : Regular Ω (i+1) z := ⟨hz.1.1,fun j hj => hz.1.2 j (by omega)⟩
  exact hc _ (hr.section h).1

theorem quadric_table (hd : 1 ≤ n) (h : Domain ∞ Ω)
    (hg : ∀ y ∈ frontier Ω, Q.value (quadOffset Q e y) = 0 ∧ Q.gradient (quadOffset Q e y) ≠ 0) :
    FiniteOrder Ω ∧ IvriiNull Ω ∧ flowMeasure Ω (exceptional Ω) = 0 ∧
    Covered (2*(n+1)-3) (sectionSpace Ω) (periodic Ω) ∧
    Covered (2*(n+1)-2) (phase Ω) (periodicFlow Ω) ∧
    dimH (periodic Ω) ≤ ((2*(n+1)-3 : ℕ) : ℝ≥0∞) ∧
    dimH (periodicFlow Ω) ≤ ((2*(n+1)-2 : ℕ) : ℝ≥0∞) := by
  have hf := finite_order_quadric (Q := Q) (e := e) hd h
    fun y hy => ⟨(hg y hy).2,Eventually.of_forall fun a ha => (hg a ha).1⟩
  have hd' : 2 ≤ n+1 := by omega
  exact ⟨hf,hf.nullity hd',exceptional_null hd' h,hf.section_cover h,hf.flow_cover hd' h,
    hf.dimensions hd'⟩

end Ivrii
