module
public import TwoTermWeylLawLean.R9Ivrii.PhysicalMarks

/-! ## Actual flat boundary pieces and two unrestricted reflections -/

@[expose] public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal
open scoped Topology ContDiff
namespace Ivrii

variable {n q : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)} {A : Ivrii.Formal.Path n}

def PlanePatch {d : ℕ} (Ω : Set (E d)) (p : E d) : Prop :=
  ∃ N : Fin d → ℝ, N ≠ 0 ∧
    ∀ᶠ y in 𝓝 p, y ∈ frontier Ω → (∑ j, N j * (y j - p j)) = 0

theorem RecordsQuadrics.plane (m : RecordsQuadrics Ω z q A) {i : ℕ} (hi : i < q)
    (hf : PlanePatch Ω (pos ((B Ω)^[i+1] z))) :
    ∀ j, ∃ r : ℝ, (A.graph i).normal (A.p (i+1)) j = C r := by
  let p := pos ((B Ω)^[i+1] z)
  obtain ⟨N,hN,hp⟩ := hf
  let e : Axes n := Fintype.equivOfCardEq (by simp [Axis])
  have hn : N ∘ e ≠ 0 := by
    intro he
    apply hN
    funext j
    obtain ⟨k,rfl⟩ := e.surjective j
    exact congrFun he k
  let Q : Quadric n := ⟨p ∘ e,N ∘ e,hn,fun _ _ => 0⟩
  have he : QuadricPatch Ω Q e p := by
    have hid (r : ℝ) : algebraMap ℝ ℝ r = r := rfl
    constructor
    · have hg : Q.gradient (quadOffset Q e p) = N ∘ e := by
        funext j
        simp [Quadric.gradient,Q]
      rwa [hg]
    · filter_upwards [hp] with y hy
      intro hy'
      simpa only [Quadric.value,Quadric.form,Quadric.lin,quadOffset,Q,hid,zero_mul,
        Finset.sum_const_zero,zero_add,Function.comp_apply,Equiv.sum_comp e
          (fun j => N j * (y j-p j))] using
        (show (∑ j, N j * (y j-p j)) = 0 from hy hy')
  obtain ⟨_,s,hs,hg⟩ := m i hi Q e he
  have hgrad (j : Axis n) : C (N j) = s * (A.graph i).normal (A.p (i+1)) j := by
    simpa only [Quadric.gradient,Q,Function.comp_apply,Equiv.apply_symm_apply,map_zero,
      zero_mul,Finset.sum_const_zero,zero_add,← c_eq_algebraMap] using hg (e.symm j)
  have hs' : C (N ((A.graph i).axes none)) = s := by
    rw [hgrad]
    simp [Graph.normal]
  intro j
  let u := (A.graph i).normal (A.p (i+1)) j
  have hc := congrArg (fun a => (C (constantCoeff a) : R n)) (hgrad j)
  rw [map_mul,constantCoeff_C,← hs',constantCoeff_C,map_mul,hs'] at hc
  exact ⟨constantCoeff u,mul_left_cancel₀ hs ((hgrad j).symm.trans hc)⟩

theorem detected_two_arbitrary {j k : ℕ} (hd : 1 ≤ n) (h : Domain ∞ Ω)
    (hz : z ∈ fixed Ω q) (hj : j < k) (hk : k < q)
    (hf : ∀ i < q, i ≠ j → i ≠ k → PlanePatch Ω (pos ((B Ω)^[i+1] z))) :
    ∃ r, Detected Ω q z r := by
  by_contra hflat
  obtain ⟨A,hA,hi,ha,hm⟩ := flat_return_marks h (by omega) hz hflat
  have he := formal_planes_except_two hd hA hi hj hk
    (fun i hi' hj' hk' => hm.plane hi' (hf i hi' hj' hk'))
  rw [he,map_zero] at ha
  exact (lt_irrefl _) ha

end Ivrii
