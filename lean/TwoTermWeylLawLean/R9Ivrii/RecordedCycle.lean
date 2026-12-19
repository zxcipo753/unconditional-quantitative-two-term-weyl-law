module
public import TwoTermWeylLawLean.R9Ivrii.NonalgebraicPatch
public import TwoTermWeylLawLean.R9Ivrii.NonalgebraicEnds

/-! ## A flat return records every nonalgebraic patch and every local quadric -/

@[expose] public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal
open scoped Topology ContDiff
namespace Ivrii

variable {n q : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}

structure RecordedCycle (Ω : Set (E (n+1))) (z : State (n+1)) (q : ℕ)
    (A : Ivrii.Formal.Path n) : Prop where
  valid : Valid q A
  closeP : A.p q = A.p 0
  closeU : A.u q = A.u 0
  positive : ∀ i < q, 0 < constantCoeff (A.travel i)
  quadrics : RecordsQuadrics Ω z q A
  nonalg : ∀ i < q, NonalgebraicPatch Ω (pos ((B Ω)^[i+1] z)) →
    AlgebraicIndependent ℝ (A.p (i+1))

theorem recorded_cycle (h : Domain ∞ Ω) (hq : 0 < q) (hz : z ∈ fixed Ω q)
    (hflat : ¬∃ t, Detected Ω q z t) : ∃ A, RecordedCycle Ω z q A := by
  obtain ⟨U,p,x,hp,hx,rfl⟩ := h.section_chart hz.1.1
  obtain ⟨v,hv⟩ := hp.formal_full h hx
  have hd := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)
  have hs := hp.section_near hx
  obtain ⟨A,hA,hP,hD,hT⟩ := orbit_valid h hd hs hz.1 v hv hq
  have hd' := (orbitChart_smooth h hd hs hz.1 q le_rfl).1
  have he : ∀ k, iteratedFDeriv ℝ k (fun y => orbitChart Ω p q y - p y) x = 0 :=
    undetected_flat h hp hx hz hflat
  refine ⟨A,hA,?_,?_,hT,?_,?_⟩
  · rw [hP]
    exact vectorTaylor_flat v (Ball.location _) hd' hd he
  · rw [hD]
    exact vectorTaylor_flat v (Ball.direction _) hd' hd he
  · intro i hle Q e hpatch
    obtain ⟨hc',hm⟩ := orbitChart_smooth h hd hs hz.1 (i+1) hle
    have hf := pos_smooth.contDiffAt.comp x hc'
    obtain ⟨hv',hg⟩ := hpatch.lift (P := pos ∘ orbitChart Ω p (i+1)) (x := x) v hf
      (hm.mono fun _ hy => hy.1)
    apply quadric_incidence hA hle
    · rw [hP]
      exact hv'
    · rw [hP]
      exact hg
  · intro i hi h0
    have hf : Full (A.p (i+1)) (A.u i) := by
      rw [hA.line i hi]
      exact (hA.full_at i hi.le).shift _
    have hu := hA.unit i hi.le
    rw [hP,hD] at hf
    rw [hD] at hu
    rw [hP]
    exact h0.orbit h hd hs hz.1 v i hi hf hu

variable {A : Ivrii.Formal.Path n}

theorem RecordedCycle.identity (h : RecordedCycle Ω z q A) :
    IdentityOnLines q A (identityMotion n) :=
  ⟨by simpa only [identity_rotate] using h.closeU,0,by simp [h.closeP]⟩

theorem RecordedCycle.nonzero (h : RecordedCycle Ω z q A) (hq : 0 < q) :
    action q A (identityMotion n) ≠ 0 := by
  have ha := cyclic_positive h.valid hq h.closeU h.closeP h.positive
  intro he
  rw [he,map_zero] at ha
  exact (lt_irrefl _) ha

theorem RecordedCycle.mark (h : RecordedCycle Ω z q A) (i : ℕ) (hi : i < q) :
    NonalgebraicPatch Ω (pos ((B Ω)^[i+1] z)) ∨ PlanePatch Ω (pos ((B Ω)^[i+1] z)) →
      PlaneOrNonalgebraic (A.graph i) (A.p (i+1)) :=
  Or.imp (h.nonalg i hi) (h.quadrics.plane hi)

end Ivrii
