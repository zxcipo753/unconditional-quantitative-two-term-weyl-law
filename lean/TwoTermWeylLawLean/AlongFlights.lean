module

public import TwoTermWeylLawLean.FlowVolume

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Collar

variable {d : ℕ} {Ω : Set (V d)} {o : Orbit d} {z : State d} {s t : ℝ}

/-- Sum a one-sided estimate, also when there are impacts exactly at
one or both ends. The value at a joint is the same for both estimates. -/
theorem along (h : Regular Ω z o) (f : ℝ → ℝ) (K : ℝ) (hst : s ≤ t)
    (hl : ∀ (i : ℤ) (u v : ℝ), s ≤ u → u ≤ v → v ≤ t →
      o.t i ≤ u → v ≤ o.t (i+1) → f v - f u ≤ K * (v-u)) :
    f t - f s ≤ K * (t-s) := by
  obtain ⟨i,hi⟩ := h.cover s
  obtain ⟨j,hj⟩ := h.cover t
  have hij : i ≤ j := by
    have := h.mono.lt_iff_lt.mp (hi.1.trans_lt (hst.trans_lt hj.2))
    omega
  suffices hh : ∀ k : ℤ, i ≤ k → ∀ v ∈ Icc s t, o.t k ≤ v → v ≤ o.t (k+1) →
      f v - f s ≤ K * (v-s) from hh j hij t ⟨hst,le_rfl⟩ hj.1 hj.2.le
  intro k
  induction k using Int.inductionOn' (b := i) with
  | zero => exact fun _ v hv _ hh => hl i s v le_rfl hv.1 hv.2 hi.1 hh
  | succ k hk ih =>
    intro _ v hv hlv hrv
    have hu := hi.2.le.trans (h.mono.monotone (show i+1 ≤ k+1 by omega))
    have ht := hlv.trans hv.2
    have h₁ := ih hk _ ⟨hu,ht⟩ (h.mono (by omega)).le le_rfl
    have h₂ := hl (k+1) _ v hu hlv hv.2 le_rfl hrv
    linarith
  | pred k hk _ => intro he; omega

theorem flight_position (ho : IsOpen Ω) (h : Regular Ω z o) {i : ℤ}
    (ht : t ∈ Icc (o.t i) (o.t (i+1))) :
    (Impact.flow Ω t z).1 = o.atFlight i t := by
  rcases ht.2.eq_or_lt with rfl|he
  · have hp := Impact.flow_at ho h (T := o.t (i+1)) (i := i+1)
      ⟨le_rfl,h.mono (by omega)⟩
    rw [h.endpt]
    simpa only [Impact.embedState,Orbit.atFlight,sub_self,zero_smul,add_zero] using
      congrArg Prod.fst hp
  exact congrArg Prod.fst (Impact.flow_at ho h (i := i) ⟨ht.1,he⟩)

theorem flow_closure (ho : IsOpen Ω) (h : Regular Ω z o) (t : ℝ) :
    (Impact.flow Ω t z).1 ∈ closure Ω := by
  obtain ⟨i,hi⟩ := h.cover t
  rw [flight_position ho h (i := i) ⟨hi.1,hi.2.le⟩]
  rcases hi.1.eq_or_lt with rfl|hh
  · rw [Orbit.atFlight,sub_self,zero_smul,add_zero]
    exact (h.hit _).1
  exact subset_closure (h.openFlight _ _ ⟨hh,hi.2⟩)

theorem distance_growth (ho : IsOpen Ω) (h : Regular Ω z o) (hst : s ≤ t) :
    sd Ω (Impact.flow Ω t z).1 - sd Ω (Impact.flow Ω s z).1 ≤ t-s := by
  apply le_trans (along h (fun u => sd Ω (Impact.flow Ω u z).1) 1 hst ?_) (by simp)
  intro i u v _ huv _ hu hv
  have h₁ := flight_position ho h (t := u) (i := i) ⟨hu,huv.trans hv⟩
  have h₂ := flight_position ho h (t := v) (i := i) ⟨hu.trans huv,hv⟩
  have hle := (lipschitz_infDist_pt Ωᶜ).dist_le_mul (Impact.flow Ω v z).1 (Impact.flow Ω u z).1
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hle
  simp only [sd,infDist_zero_of_mem_closure (flow_closure ho h _),sub_zero,one_mul]
  refine (le_of_abs_le hle).trans_eq ?_
  rw [h₁,h₂,dist_eq_norm,show o.atFlight i v - o.atFlight i u = (v-u) • o.u i by
    unfold Orbit.atFlight; module,norm_smul,h.speed,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr huv)]

end Collar
end Weyl
