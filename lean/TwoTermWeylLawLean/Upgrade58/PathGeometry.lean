module

public import TwoTermWeylLawLean.Upgrade58.CollarScales
public import TwoTermWeylLawLean.Upgrade58.PathBox

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal Topology

namespace Weyl.Upgrade58
open Impact Charge Collar

variable {d L q : ℕ} {Ω : Set (V d)} {G : MvPolynomial (Fin d) ℝ}
  {z : State d} {o : Orbit d} {s c H τ : ℝ}

theorem incidence_lower (hΩ : Domain Ω) (hz : z ∉ largeCollar Ω L)
    (ho : Regular Ω z o) {i : ℤ} (hi : 0 ≤ o.t i) (hi' : o.t i ≤ L) :
    (L:ℝ)⁻¹ < alpha Ω o i := by
  by_contra! h
  apply hz
  right
  have hh := hit_values hΩ.2.2.1 ho i
  refine ⟨⟨o,ho⟩,o.t i,⟨?_,?_⟩,hh.1.trans_le (sq_nonneg _),?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) L]
  · linarith [Nat.cast_nonneg (α := ℝ) L]
  · simpa using hh.2.trans_le h

theorem segment_lower (hΩ : Domain Ω) (hz : z ∉ largeCollar Ω L)
    (ho : Regular Ω z o) (hs : o.t q ≤ s)
    (he : ‖o.atFlight q s - z.1‖ ≤ (L:ℝ)⁻¹ / 2) :
    (L:ℝ)⁻¹ < o.t 1 ∧ (L:ℝ)⁻¹ / 2 < s - o.t q := by
  have hsd : (L:ℝ)⁻¹ < sd Ω z.1 := lt_of_not_ge fun h => hz (Or.inl h)
  have hd (i : ℤ) : (L:ℝ)⁻¹ < dist z.1 (o.y i) := by
    rw [sd_inside ho.1] at hsd
    exact hsd.trans_le (infDist_le_dist_of_mem (ho.outside hΩ.2.2.1 i))
  constructor
  · have h := hd 1
    have hy : o.y 1 = z.1 + o.t 1 • z.2.val := by
      simpa using (ho.endpt 0).symm.trans (ho.initialLine (o.t (0+1)))
    rwa [hy,dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_pos ho.2.2.1,← ho.2.2.2.2.1,ho.speed,mul_one] at h
  · have ht := (hd q).trans_le (dist_triangle _ (o.atFlight q s) _)
    rw [dist_comm z.1,dist_eq_norm,dist_eq_norm] at ht
    have heq : ‖o.atFlight q s - o.y q‖ = s - o.t q := by
      rw [Orbit.atFlight,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hs),ho.speed,mul_one]
    linarith

theorem segment_bounds (hΩ : Domain Ω) (hc : 0 < c)
    (hsp : ∀ i : ℤ, o.t i + c * alpha Ω o i ≤ o.t (i+1))
    (hz : z ∉ largeCollar Ω L) (ho : Regular Ω z o) (hq : 1 ≤ q)
    (hs : o.t q ≤ s) (hs' : s ≤ L) (he : ‖o.atFlight q s - z.1‖ ≤ (L:ℝ)⁻¹ / 2)
    (hl : (L:ℝ) ≤ H) (ha : H⁻¹ ≤ (L:ℝ)⁻¹ / 2) (hb : H⁻¹ ≤ c * (L:ℝ)⁻¹) :
    ∀ i ≤ q, segmentTime o q s i ∈ Icc H⁻¹ H := by
  obtain ⟨h₁,h₂⟩ := segment_lower hΩ hz ho hs he
  have ht : o.t q ≤ H := hs.trans (hs'.trans hl)
  have hi (i : ℕ) (h : 1 ≤ i) : 0 < o.t i :=
    ho.2.2.1.trans_le (ho.mono.monotone (by exact_mod_cast h))
  intro i h
  by_cases h0 : i = 0
  · subst i
    simp only [segmentTime,show 0 ≠ q by omega,ite_false,ite_true,Nat.cast_zero,zero_add,sub_zero]
    exact ⟨by linarith [show 0 ≤ (L:ℝ)⁻¹ by positivity],
      (ho.mono.monotone (by exact_mod_cast hq)).trans ht⟩
  have hip := hi i (by omega)
  rcases h.eq_or_lt with rfl | hi'
  · simp only [segmentTime,ite_true,h0,ite_false]
    exact ⟨ha.trans h₂.le,by linarith⟩
  have hu : o.t (i+1) ≤ o.t q := ho.mono.monotone (by omega)
  have hh : o.t i ≤ L := (ho.mono.monotone (by omega : (i:ℤ) ≤ q)).trans (hs.trans hs')
  have hn := incidence_lower hΩ hz ho hip.le hh
  simp only [segmentTime,h0,hi'.ne,ite_false]
  exact ⟨by linarith [hsp i,mul_le_mul_of_nonneg_left hn.le hc.le], by linarith⟩

theorem vertex_bounds (ho : Regular Ω z o) (hs : s ∈ Ico (o.t q) (o.t (q+1)))
    (hR : ∀ x ∈ closure Ω, ‖x‖ ≤ H) :
    ∀ i : ℕ, ∀ j, |vertex o z q s i j| ≤ H := by
  intro i j
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le _ _).trans (hR _ ?_)
  unfold vertex
  split
  · exact subset_closure ho.1
  split
  · rcases hs.1.eq_or_lt with h|h
    · rw [← h]
      simpa [Orbit.atFlight] using (ho.hit q).1
    · exact subset_closure (ho.openFlight q _ ⟨h,hs.2⟩)
  exact (ho.hit _).1

theorem incidence_gradient (hΩ : Domain Ω) (hw : ∀ y ∈ frontier Ω, wallValue G y = 0)
    (hz : z ∉ largeCollar Ω L) (ho : Regular Ω z o)
    (hs : o.t q ≤ L) (ht : 0 ≤ τ)
    (hg : ∀ i : ℕ, i < q → τ ≤ ‖gradient (wallValue G) (o.y (i+1))‖)
    (hH : H⁻¹ ≤ (L:ℝ)⁻¹ * τ) :
    ∀ i : ℕ, i < q → H⁻¹ ≤ |⟪o.u i,gradient (wallValue G) (o.y (i+1))⟫| := by
  intro i hi
  obtain ⟨r,hr⟩ := wall_normal hΩ hw (ho.hit (i+1))
  have hh := hg i hi
  rw [hr,norm_smul,normal_norm hΩ (ho.hit _),mul_one,Real.norm_eq_abs] at hh
  have ha := incidence_lower hΩ hz ho (hit_positive ho i).le
    ((ho.mono.monotone (by omega : (i:ℤ)+1 ≤ q)).trans hs)
  rw [alpha,add_sub_cancel_right] at ha
  rw [hr,real_inner_smul_right,abs_mul,mul_comm]
  exact hH.trans (mul_le_mul (ha.le.trans (le_abs_self _)) hh ht (abs_nonneg _))

end Weyl.Upgrade58
