module
public import TwoTermWeylLawLean.R9Ivrii.SpacedWord
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.CyclicTower
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.FivePatches

/-! # Detection from local polynomial equations of separated degrees -/
@[expose] public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal Ivrii.Formal.NullArc
open scoped Topology ContDiff
namespace Ivrii
variable {n q : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}

def PatchEquation (Ω : Set (E (n+1))) (p : E (n+1)) (F : MvPolynomial (Axis n) ℝ) : Prop :=
  ∀ᶠ y in 𝓝 p, y ∈ frontier Ω → MvPolynomial.aeval (fun j => y j) F = 0

def PatchSize (Ω : Set (E (n+1))) (p : E (n+1)) (m : ℕ) : Prop :=
  (m = 0 ∧ (NonalgebraicPatch Ω p ∨ PlanePatch Ω p)) ∨
  (3 ≤ m ∧ ∃ F : MvPolynomial (Axis n) ℝ, PatchEquation Ω p F ∧
    Irreducible (complexifyPoly (Axis n) F) ∧ F.totalDegree = m)

theorem record_equations (h : Domain ∞ Ω) (hq : 0 < q) (hz : z ∈ fixed Ω q)
    (hflat : ¬∃ t, Detected Ω q z t) : ∃ A, RecordedCycle Ω z q A ∧
      ∀ i < q, ∀ F, PatchEquation Ω (pos ((B Ω)^[i+1] z)) F →
        MvPolynomial.aeval (A.graph i).plot F = 0 := by
  obtain ⟨U,p,x,hp,hx,rfl⟩ := h.section_chart hz.1.1
  obtain ⟨v,hv⟩ := hp.formal_full h hx
  have hd := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)
  have hs := hp.section_near hx
  obtain ⟨A,hA,hP,hD,hT⟩ := orbit_valid h hd hs hz.1 v hv hq
  have hd' := (orbitChart_smooth h hd hs hz.1 q le_rfl).1
  have he : ∀ k, iteratedFDeriv ℝ k (fun y => orbitChart Ω p q y - p y) x = 0 :=
    undetected_flat h hp hx hz hflat
  refine ⟨A,⟨hA,?_,?_,hT,?_,?_⟩,?_⟩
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
  · intro i hi F hF
    have hf : Full (A.p (i+1)) (A.u i) := by
      rw [hA.line i hi]
      exact (hA.full_at i hi.le).shift _
    have hg := hA.incidence i hi
    have hinj := graph_subst_injective hf (hA.unit i hi.le) hg (hA.transverse i hi)
    rw [← map_eq_zero_iff _ hinj,algHom_aeval_eq,hg.plot,hP]
    obtain ⟨hc,hm⟩ := orbitChart_smooth h hd hs hz.1 (i+1) hi
    let Y := pos ∘ orbitChart Ω p (i+1)
    have hY : ContDiffAt ℝ ∞ Y x := pos_smooth.contDiffAt.comp x hc
    have he' : (fun y => MvPolynomial.aeval (fun j => Y y j) F) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hY.continuousAt.eventually hF,hm] with y hy hy'
      exact hy hy'.1
    change MvPolynomial.aeval (vectorTaylor v x Y) F = 0
    rw [← (expand_polynomial F v hY).2,taylorAt_congr v he',taylorAt_zero]

theorem detected_spaced (hn : 1 ≤ n) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω (q+2))
    (m : ℕ → ℕ) (hp : ∀ i < q, PatchSize Ω (pos ((B Ω)^[1+i+1] z)) (m i))
    (hm : ∀ i j, i < j → j < q → 3 ≤ m i → 3 ≤ m j → Apart (m i) (m j)) :
    ∃ k, Detected Ω (q+2) z k := by
  by_contra he
  obtain ⟨A,hA,hF⟩ := record_equations h (by omega) hz he
  apply hA.nonzero (by omega)
  apply formal_spaced hn hA.valid hA.identity (m := m)
  refine ⟨?_,hm⟩
  intro i hi
  rcases hp i hi with ⟨h0,hg⟩|⟨hd,F,hp',hir,hdeg⟩
  · exact .inl ⟨h0,hA.mark (1+i) (by omega) hg⟩
  exact .inr ⟨hd,F,hF (1+i) (by omega) F hp',hir,hdeg⟩

end Ivrii
