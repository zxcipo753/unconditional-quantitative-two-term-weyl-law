module
public import TwoTermWeylLawLean.R9Ivrii.QuadricTable
public import TwoTermWeylLawLean.R9Ivrii.TwoBlocks
public import TwoTermWeylLawLean.R9Ivrii.TwoFree

/-! ## Recording all local quadratic incidences on the physical Taylor path -/

@[expose] public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal
open scoped Topology ContDiff
namespace Ivrii

variable {n q : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}

def RecordsQuadrics (Ω : Set (E (n+1))) (z : State (n+1)) (q : ℕ)
    (A : Ivrii.Formal.Path n) : Prop :=
  ∀ i < q, ∀ (Q : Quadric n) (e : Axes n), QuadricPatch Ω Q e (pos ((B Ω)^[i+1] z)) →
    Q.At e (A.p (i+1)) ((A.graph i).normal (A.p (i+1)))

theorem flat_return_marks (h : Domain ∞ Ω) (hq : 0 < q) (hz : z ∈ fixed Ω q)
    (hflat : ¬∃ k, Detected Ω q z k) :
    ∃ A : Ivrii.Formal.Path n, Valid q A ∧ IdentityOnLines q A (identityMotion n) ∧
      0 < constantCoeff (action q A (identityMotion n)) ∧ RecordsQuadrics Ω z q A := by
  obtain ⟨U,p,x,hp,hx,rfl⟩ := h.section_chart hz.1.1
  obtain ⟨v,hv⟩ := hp.formal_full h hx
  have hd := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)
  have hs := hp.section_near hx
  obtain ⟨A,hA,hP,hD,hT⟩ := orbit_valid h hd hs hz.1 v hv hq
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
  refine ⟨A,hA,hi,cyclic_positive hA hq hU hX hT,?_⟩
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

theorem detected_two_blocks {Q D : Quadric n} {a b : Axes n} {k : ℕ}
    (hd : 1 ≤ n) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω q) (hk : k < q)
    (hf : ∀ i < k, QuadricPatch Ω Q a (pos ((B Ω)^[i+1] z)))
    (hb : ∀ i, k < i → i < q → QuadricPatch Ω D b (pos ((B Ω)^[i+1] z))) :
    ∃ m, Detected Ω q z m := by
  by_contra hflat
  obtain ⟨A,hA,hi,ha,hm⟩ := flat_return_marks h (by omega) hz hflat
  have he := formal_two_blocks (Q := Q) (D := D) (e := a) (b := b) hd hA hi
    (by omega : k+1+(q-(k+1)) = q)
    (fun i hi' => hm i (by omega) Q a (hf i hi'))
    (fun i ht hu => hm i hu D b (hb i ht hu))
  rw [he,map_zero] at ha
  exact (lt_irrefl _) ha

end Ivrii
