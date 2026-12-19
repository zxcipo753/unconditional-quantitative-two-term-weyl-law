module
public import TwoTermWeylLawLean.R9Ivrii.UnequalLink

/-! # The intrinsic degree of a marked point under a change of frame -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

open MvPolynomial
variable {G : Graph n} {p : V n} {m r : ℕ}

def EquationBound (p : V n) (r : ℕ) : Prop :=
  ∃ F : MvPolynomial (Axis n) ℝ, F ≠ 0 ∧ aeval p F = 0 ∧ F.totalDegree ≤ r

theorem EquationBound.apply (h : EquationBound p r) (g : Motion n) :
    EquationBound (g.apply p) r := by
  obtain ⟨F,hn,hz,hd⟩ := h
  refine ⟨aeval g.inverse.affinePoly F, (map_ne_zero_iff _ g.inverse.aeval_injective).mpr hn, ?_,
    (g.inverse.degree_aeval F).trans hd⟩
  have he : (aeval (g.apply p) : MvPolynomial (Axis n) ℝ →ₐ[ℝ] R n) ∘ g.inverse.affinePoly = p := by
    have h1 (w : V n) : (aeval w : MvPolynomial (Axis n) ℝ →ₐ[ℝ] R n) ∘ g.inverse.affinePoly =
        g.inverse.apply w := by
      funext i
      simp [Motion.affinePoly,Motion.apply,Motion.rotate,Motion.shift,Matrix.mulVec,dotProduct,
        MvPowerSeries.c_eq_algebraMap]
    rw [h1,g.inverse_apply]
  rw [algHom_aeval_eq,he,hz]

structure RankedMark (G : Graph n) (p : V n) (m : ℕ) : Prop where
  lower : 2 ≤ m
  degree : ∀ r, EquationBound p r ↔ m ≤ r
  equation : ∃ F : MvPolynomial (Axis n) ℝ, aeval G.plot F = 0 ∧
    Irreducible (complexifyPoly (Axis n) F) ∧ F.totalDegree = m ∧
    aeval p F = 0 ∧ gradient F p ≠ 0

theorem Valid.rank_mark (h : Valid 1 P)
    (ha : ¬ PlaneOrNonalgebraic (P.graph 0) (P.p 1)) :
    ∃ m, RankedMark (P.graph 0) (P.p 1) m := by
  have hn : ¬ (P.graph 0).nonalgebraic := fun hn =>
    ha (.inl ((h.nonalgebraic_at Nat.one_pos).mp hn))
  obtain ⟨F,hF,hz,hdv,_,_,hir,hd,hpos⟩ := graph_minimal_poly_abs_irred hn
  have hi := h.incidence 0 Nat.one_pos
  have hf : Full (P.p 1) (P.u 0) := by
    rw [h.line 0 Nat.one_pos]
    exact h.full.shift _
  have hinj := graph_subst_injective hf (h.unit 0 (Nat.zero_le _)) hi (h.transverse 0 Nat.one_pos)
  have he (Q : MvPolynomial (Axis n) ℝ) :
      aeval (P.p 1) Q = 0 ↔ aeval (P.graph 0).plot Q = 0 := by
    rw [← map_eq_zero_iff _ hinj (x := aeval (P.graph 0).plot Q),algHom_aeval_eq,hi.plot]
  refine ⟨_,totalDegree_ge_two_of_non_hyperplane hi (fun hp => ha (.inr hp)) hz hd hpos,
    ?_,F,hz,hir,rfl,(he F).mpr hz,fun hg => hd ((he _).mp (congrFun hg _))⟩
  intro r
  constructor
  · rintro ⟨Q,hQ,hq,hr⟩
    exact (totalDegree_le_of_dvd_of_isDomain ((hdv Q).mp ((he Q).mp hq)) hQ).trans hr
  · exact fun hr => ⟨F,hF,(he F).mpr hz,hr⟩

theorem RankedMark.high (h : RankedMark G p m) (hm : 4 ≤ m) : HighMirror G := by
  obtain ⟨F,hz,hi,he,_⟩ := h.equation
  exact ⟨F,hz,hi,by omega⟩

theorem RankedMark.light (h : RankedMark G p m) (hm : m ≤ 3) : LightMark p :=
  LowDegree.light ((h.degree 3).mpr hm)

theorem RankedMark.sheet (h : RankedMark (P.graph 0) (P.p 1) m) (hv : Valid 1 P)
    (hs : Start P e b) : ExactSheet m e (phaseEmb n ∘ b) (singleField P b) := by
  obtain ⟨F,hz,hir,he,_⟩ := h.equation
  obtain ⟨i,w⟩ := hv.section_tangent hs hz hir (he.symm ▸ h.lower)
  have ha : ¬ (P.graph 0).nonalgebraic := fun hi =>
    hir.ne_zero (by rw [(algebraicIndependent_iff.mp hi) F hz,map_zero])
  exact ⟨F,_,i,w,hir,he,(hv.incidence 0 Nat.one_pos).section_root
    (fun j => (incident_shift_coordinates hv hs.chart j).2) hz,hv.one_sheet hs ha⟩

theorem RankedMark.outgoing (h : RankedMark (P.graph 0) (P.p 1) m) (hv : Valid 1 P)
    (hs : Start P e b) (ht : Start (P.suffix 1) a c) :
    ExactSheet m a (phaseEmb n ∘ c) (singleField P b) := by
  unfold singleField
  rw [pathField_reverse_C n hv hs.first hs.chart ht.first ht.chart]
  exact RankedMark.sheet (P := P.back 1) h hv.back ⟨ht.first,ht.chart,ht.jac⟩

theorem Start.transport (hv : Valid 1 P) (hs : Start P e b) (ht : Start (P.suffix 1) a c)
    {T : Subfield (PhaseAlg n)} (hle : singleField P b ≤ T) :
    scale φ (P.u 0) e ∈ T ↔ scale φ (P.u 1) a ∈ T := by
  have forward {Q : Path n} {j : Axes n} {u : Vars n → R n} (h : Valid 1 Q) (h₀ : Start Q j u)
      (hT : singleField Q u ≤ T) (hx : scale φ (Q.u 0) j ∈ T) (l : Axes n) :
      scale φ (Q.u 1) l ∈ T := by
    have hm := h₀.at_cut (PhaseFrac n) h
    have hh := imaginaryBase_mem (fracToAlg n) (phaseI n) (hm.2 (l none))
    rw [map_mul,scale,map_inv₀] at hh
    have hy : scale φ (Q.u 0) j * φ (Q.u 1 (l none)) ∈ T := by
      apply hT
      rw [singleField,pathField_complex_eq]
      exact hh
    have hz : scale φ (Q.u 0) j ≠ 0 := by
      have hh' := (map_ne_zero_iff (fracToAlg n) (fracToAlg_injective n)).mpr hm.1
      rw [scale,map_inv₀] at hh'
      exact hh'
    have hu := T.mul_mem (T.inv_mem hx) hy
    rw [inv_mul_cancel_left₀ hz] at hu
    exact T.inv_mem hu
  refine ⟨fun hh => forward hv hs hle hh a,fun hh => ?_⟩
  apply forward (Q := P.back 1) hv.back (show Start (P.back 1) a c from
    ⟨ht.first,ht.chart,ht.jac⟩) _ hh e
  unfold singleField at *
  rwa [← pathField_reverse_C n hv hs.first hs.chart ht.first ht.chart]

end Ivrii.Formal
