module
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.FiveContact
public import TwoTermWeylLawLean.R9Ivrii.RecordPolynomials
public import TwoTermWeylLawLean.R9Ivrii.FiveLowDegree

/-! # Five-periodic billiards with two contacts on locally constrained patches -/

@[expose] public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal Ivrii.Formal.NullArc
open scoped Topology ContDiff
namespace Ivrii

variable {n : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}

/-- The low-degree alternative needs no regularity of the defining equation. -/
def LightPatch (Ω : Set (E (n+1))) (p : E (n+1)) : Prop :=
  NonCircularPatch Ω p ∨ ∃ F : MvPolynomial (Axis n) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
    ∀ᶠ y in 𝓝 p, y ∈ frontier Ω → MvPolynomial.aeval (fun i => y i) F = 0

theorem LightPatch.lift {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Z} {P : Z → E (n+1)} (hg : LightPatch Ω (P x)) (v : Vars n → Z)
    (hp : ContDiffAt ℝ ∞ P x) (hb : ∀ᶠ y in 𝓝 x, P y ∈ frontier Ω) :
    LightMark (vectorTaylor v x P) := by
  rcases hg with h|⟨F,hn,hd,hz⟩
  · exact .of_regular (h.lift v hp hb)
  refine LowDegree.light ⟨F,hn,?_,hd⟩
  have he : (fun y => MvPolynomial.aeval (fun i => P y i) F) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hp.continuousAt.eventually hz,hb] with y hy hy'
    exact hy hy'
  rw [← (expand_polynomial F v hp).2,taylorAt_congr v he,taylorAt_zero]

theorem record_light {q : ℕ} (h : Domain ∞ Ω) (hq : 0 < q) (hz : z ∈ fixed Ω q)
    (hflat : ¬∃ t, Detected Ω q z t) : ∃ A : Formal.Path n, Valid q A ∧
      A.p q = A.p 0 ∧ A.u q = A.u 0 ∧ (∀ i < q, 0 < constantCoeff (A.travel i)) ∧
      ∀ i < q, LightPatch Ω (pos ((B Ω)^[i+1] z)) → LightMark (A.p (i+1)) := by
  obtain ⟨U,p,x,hp,hx,rfl⟩ := h.section_chart hz.1.1
  obtain ⟨v,hv⟩ := hp.formal_full h hx
  have hd := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)
  have hs := hp.section_near hx
  obtain ⟨A,hA,hP,hD,hT⟩ := orbit_valid h hd hs hz.1 v hv hq
  have hd' := (orbitChart_smooth h hd hs hz.1 q le_rfl).1
  have he : ∀ k, iteratedFDeriv ℝ k (fun y => orbitChart Ω p q y - p y) x = 0 :=
    undetected_flat h hp hx hz hflat
  refine ⟨A,hA,?_,?_,hT,?_⟩
  · rw [hP]
    exact vectorTaylor_flat v (Ball.location _) hd' hd he
  · rw [hD]
    exact vectorTaylor_flat v (Ball.direction _) hd' hd he
  · intro i hi h0
    obtain ⟨hc,hm⟩ := orbitChart_smooth h hd hs hz.1 (i+1) hi
    rw [hP]
    exact LightPatch.lift (P := pos ∘ orbitChart Ω p (i+1)) (x := x) h0 v
      (pos_smooth.contDiffAt.comp x hc) (hm.mono fun _ hy => hy.1)

theorem no_five_light_cycle {P : Formal.Path n} (hn : 1 ≤ n) (h : Valid 5 P)
    (hp : P.p 5 = P.p 0) (hu : P.u 5 = P.u 0)
    (ht : ∀ i < 5, 0 < constantCoeff (P.travel i))
    {i j : ℕ} (hij : i < j) (hj : j < 5)
    (ha : LightMark (P.p (i+1))) (hb : LightMark (P.p (j+1))) : False := by
  have pairs : ∀ a b : Fin 5, a < b → ∃ r : Fin 5,
      (cycleIndex 5 r 3 = a.val ∨ cycleIndex 5 r 3 = b.val) ∧
      ((cycleIndex 5 r 2 = a.val ∨ cycleIndex 5 r 2 = b.val) ∨
       (cycleIndex 5 r 0 = a.val ∨ cycleIndex 5 r 0 = b.val)) := by decide
  obtain ⟨r,h3,h02⟩ := pairs ⟨i,hij.trans hj⟩ ⟨j,hj⟩ hij
  let A := P.roll 5 r
  have hv : Valid 5 A := h.roll r.isLt hp hu
  obtain ⟨hp',hu'⟩ := roll_closes P r.isLt
  have hi : IdentityOnLines 5 A (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using hu',0,by simpa using hp'.symm⟩
  have hx : 0 < constantCoeff (action 5 A (identityMotion n)) :=
    cyclic_positive hv (by decide) hu' hp' (fun k hle => ht _ (cycleIndex_lt r.isLt hle.le))
  have mark (k : ℕ) (he : cycleIndex 5 r k = i ∨ cycleIndex 5 r k = j) :
      LightMark (A.p (k+1)) := by
    simp only [A,Formal.Path.roll,Function.comp_apply,cycleIndex_next hp]
    rcases he with he|he
    · rw [he]; exact ha
    · rw [he]; exact hb
  have he : action 5 A (identityMotion n) = 0 := by
    rcases h02 with h2|h0
    · exact formal_five_rear hn hv hi (mark 2 h2) (mark 3 h3)
    · exact formal_five_ends hn hv hi (mark 0 h0) (mark 3 h3)
  rw [he,map_zero] at hx
  exact lt_irrefl _ hx

theorem detected_five_light_pair (hn : 1 ≤ n) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω 5)
    {i j : ℕ} (hij : i < j) (hj : j < 5)
    (ha : LightPatch Ω (pos ((B Ω)^[i+1] z))) (hb : LightPatch Ω (pos ((B Ω)^[j+1] z))) :
    ∃ t, Detected Ω 5 z t := by
  by_contra hflat
  obtain ⟨_,hv,hp,hu,ht,hm⟩ := record_light h (by decide) hz hflat
  exact no_five_light_cycle hn hv hp hu ht hij hj (hm i (hij.trans hj) ha) (hm j hj hb)

end Ivrii
