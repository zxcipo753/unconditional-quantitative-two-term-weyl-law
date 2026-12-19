module

public import TwoTermWeylLawLean.Upgrade58.SpatialLoss

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped RealInnerProductSpace ENNReal Topology

namespace Weyl.Upgrade58
open Impact

variable {d : ℕ} {Ω : Set (V d)} {G : MvPolynomial (Fin d) ℝ}

open Collar Charge

theorem position_speed (ho : IsOpen Ω) {z : State d} {o : Orbit d} (h : Regular Ω z o)
    {s t : ℝ} (hst : s ≤ t) :
    dist (flow Ω t z).1 (flow Ω s z).1 ≤ t-s := by
  let x := fun u => (flow Ω u z).1
  have hs := along h (fun u => dist (x u) (x s)) 1 hst
  simp only [dist_self, sub_zero, one_mul] at hs
  apply hs
  intro i u v _ huv _ hu hv
  refine (sub_le_iff_le_add.mpr (dist_triangle (x v) (x u) (x s))).trans_eq ?_
  unfold x
  rw [flight_position ho h (i := i) ⟨hu.trans huv,hv⟩,
    flight_position ho h (i := i) ⟨hu,huv.trans hv⟩,dist_eq_norm,
    show o.atFlight i v - o.atFlight i u = (v-u) • o.u i by
      unfold Orbit.atFlight; module,norm_smul,h.speed,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr huv)]

/-- Sampling includes the terminal time, and the subinterval from the
last sample to a weak hit may contain any number of reflections. -/
theorem hit_grid (hΩ : Domain Ω) (L N : ℕ) (hN : 0 < N)
    (δ : ℝ) (U : Set (V d)) (hm : MeasurableSet U)
    (hc : ∀ y ∈ frontier Ω, ‖gradient (wallValue G) y‖ ≤ δ →
      ball y (1 / (N:ℝ)) ⊆ U) :
    (liouville Ω).real (weakHits Ω G L δ) ≤
      ((L:ℝ)*N+1) * (liouville Ω).real (U ×ˢ univ) := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  let F := fun j : ℕ => flow Ω ((j:ℝ)/N) ⁻¹' (U ×ˢ univ)
  have hsub : weakHits Ω G L δ ⊆ ⋃ j ∈ Finset.range (L*N+1), F j := by
    rintro z ⟨o,ho,i,hi,he⟩
    let t := o.t (i+1)
    have ht : 0 < t := hit_positive ho i
    have hn : 0 < (N:ℝ) := by exact_mod_cast hN
    let j := ⌊t*N⌋₊
    have hj : (j:ℝ) ≤ t*N := Nat.floor_le (by positivity)
    have hj' : t*N < (j:ℝ)+1 := Nat.lt_floor_add_one _
    have hle : j ≤ L*N := by
      exact_mod_cast hj.trans (mul_le_mul_of_nonneg_right hi hn.le)
    refine mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by omega),?_,mem_univ _⟩
    apply hc _ (ho.hit (i+1)) he
    rw [mem_ball,dist_comm]
    have hy : (flow Ω t z).1 = o.y (i+1) := by
      rw [flight_position hΩ.2.2.1 ho (i := i+1) ⟨le_rfl,(ho.mono (by omega)).le⟩]
      simp [Orbit.atFlight]
    rw [← hy]
    refine (position_speed hΩ.2.2.1 ho ((div_le_iff₀ hn).mpr hj)).trans_lt ?_
    rw [sub_lt_iff_lt_add,← add_div,lt_div_iff₀ hn]
    linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans_eq ?_)
  have heq (j : ℕ) : (liouville Ω).real (F j) = (liouville Ω).real (U ×ˢ univ) := by
    exact congrArg ENNReal.toReal ((flow_preserving hΩ ((j:ℝ)/N)).measure_preimage
      (hm.prod MeasurableSet.univ).nullMeasurableSet)
  simp only [heq,Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,
    Nat.cast_mul,Nat.cast_one]

end Weyl.Upgrade58
