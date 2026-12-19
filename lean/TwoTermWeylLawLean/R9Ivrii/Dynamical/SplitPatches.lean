module
public import TwoTermWeylLawLean.R9Ivrii.FlankedInterval

/-! # Detection on two intervals with light end patches -/
@[expose] public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal Ivrii.Formal.NullArc
open scoped Topology ContDiff
namespace Ivrii
variable {n q r s : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}

def OnEquation (Ω : Set (E (n+1))) (p : E (n+1)) : Prop :=
  ∃ F : MvPolynomial (Axis n) ℝ, F ≠ 0 ∧ PatchEquation Ω p F

def FlankedPatches (Ω : Set (E (n+1))) (z : State (n+1)) (b r : ℕ) : Prop :=
  LightPatch Ω (pos ((B Ω)^[b+1] z)) ∧ LightPatch Ω (pos ((B Ω)^[b+(r+2)] z)) ∧
  ∃ j < r, ∀ i < r, i ≠ j → NonCircularPatch Ω (pos ((B Ω)^[b+(i+2)] z))

theorem record_split {q : ℕ} (h : Domain ∞ Ω) (hq : 0 < q) (hz : z ∈ fixed Ω q)
    (hflat : ¬∃ t, Detected Ω q z t) : ∃ A : Formal.Path n, Valid q A ∧
      A.p q = A.p 0 ∧ A.u q = A.u 0 ∧ (∀ i < q, 0 < constantCoeff (A.travel i)) ∧
      (∀ i < q, OnEquation Ω (pos ((B Ω)^[i+1] z)) → ¬ FreePos A i) ∧
      ∀ b r, b+(r+2) ≤ q → FlankedPatches Ω z b r → Flanked (A.suffix b) r := by
  obtain ⟨U,p,x,hp,hx,rfl⟩ := h.section_chart hz.1.1
  obtain ⟨v,hv⟩ := hp.formal_full h hx
  have hd := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)
  have hs := hp.section_near hx
  obtain ⟨A,hA,hP,hD,hT⟩ := orbit_valid h hd hs hz.1 v hv hq
  have hd' := (orbitChart_smooth h hd hs hz.1 q le_rfl).1
  have he : ∀ k, iteratedFDeriv ℝ k (fun y => orbitChart Ω p q y - p y) x = 0 :=
    undetected_flat h hp hx hz hflat
  have light (i : ℕ) (hi : i < q) (h0 : LightPatch Ω (pos ((B Ω)^[i+1] (p x)))) :
      LightMark (A.p (i+1)) := by
    obtain ⟨hc,hm⟩ := orbitChart_smooth h hd hs hz.1 (i+1) hi
    rw [hP]
    exact LightPatch.lift (P := pos ∘ orbitChart Ω p (i+1)) (x := x) h0 v
      (pos_smooth.contDiffAt.comp x hc) (hm.mono fun _ hy => hy.1)
  have regular (i : ℕ) (hi : i < q) (h0 : NonCircularPatch Ω (pos ((B Ω)^[i+1] (p x)))) :
      RegularMark (A.p (i+1)) := by
    obtain ⟨hc,hm⟩ := orbitChart_smooth h hd hs hz.1 (i+1) hi
    rw [hP]
    exact NonCircularPatch.lift (P := pos ∘ orbitChart Ω p (i+1)) (x := x) h0 v
      (pos_smooth.contDiffAt.comp x hc) (hm.mono fun _ hy => hy.1)
  refine ⟨A,hA,?_,?_,hT,?_,?_⟩
  · rw [hP]
    exact vectorTaylor_flat v (Ball.location _) hd' hd he
  · rw [hD]
    exact vectorTaylor_flat v (Ball.direction _) hd' hd he
  · rintro i hi ⟨F,hF,h0⟩ hf
    apply hF
    apply algebraicIndependent_iff.mp hf
    obtain ⟨hc,hm⟩ := orbitChart_smooth h hd hs hz.1 (i+1) hi
    let Y := pos ∘ orbitChart Ω p (i+1)
    have hY : ContDiffAt ℝ ∞ Y x := pos_smooth.contDiffAt.comp x hc
    have he' : (fun y => MvPolynomial.aeval (fun j => Y y j) F) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hY.continuousAt.eventually h0,hm] with y hy hy'
      exact hy hy'.1
    rw [hP]
    change MvPolynomial.aeval (vectorTaylor v x Y) F = 0
    rw [← (expand_polynomial F v hY).2,taylorAt_congr v he',taylorAt_zero]
  · rintro b r hb ⟨hl,hr,j,hj,hm⟩
    refine ⟨light b (by omega) hl,?_,j,hj,?_⟩
    · exact light (b+(r+1)) (by omega) hr
    · intro i hi hn
      exact regular (b+(i+1)) (by omega) (hm i hi hn)

theorem detected_flanked (hn : 1 ≤ n) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω ((r+2)+(s+2)))
    (hl : FlankedPatches Ω z 0 r) (hr : FlankedPatches Ω z (r+2) s)
    (ha : ∀ i < s+2, OnEquation Ω (pos ((B Ω)^[r+2+i+1] z))) :
    ∃ k, Detected Ω ((r+2)+(s+2)) z k := by
  by_contra hf
  obtain ⟨A,hA,hp,hu,ht,he,hg⟩ := record_split h (by omega) hz hf
  have hi : IdentityOnLines ((r+2)+(s+2)) A (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using hu,0,by simp [hp]⟩
  have hh := cyclic_positive hA (by omega) hu hp ht
  have hl' : Flanked A r := by
    simpa only [Flanked,Path.suffix,Nat.zero_add] using hg 0 r (by omega) hl
  rw [formal_flanked hn hA hi (fun i hi => he (r+2+i) (by omega) (ha i hi))
    hl' (hg (r+2) s le_rfl hr),map_zero] at hh
  exact lt_irrefl _ hh

end Ivrii
