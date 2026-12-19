module

public import TwoTermWeylLawLean.BorelGraph

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d : ℕ} {Ω : Set (V d)} {z : State d} {o : Orbit d}

def spatial (Ω : Set (V d)) (q : ℕ) : Set (State d) :=
  {z | ∃ o, Regular Ω z o ∧ ∃ s ∈ Ico (o.t q) (o.t (q+1)), o.atFlight q s = z.1}

def loopLength (o : Orbit d) (q : ℕ) (x : V d) : ℝ :=
  ⟪x - o.y q,o.u q⟫

def loopDefect (o : Orbit d) (q : ℕ) (x : V d) : V d :=
  o.y q + loopLength o q x • o.u q - x

theorem loop_projection (h : Regular Ω z o) (q : ℕ) (s : ℝ)
    (hs : o.atFlight q s = z.1) :
    loopLength o q z.1 = s - o.t q ∧ loopDefect o q z.1 = 0 := by
  have hl : loopLength o q z.1 = s - o.t q := by
    rw [loopLength,← hs,Orbit.atFlight,add_sub_cancel_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,h.speed,one_pow,mul_one]
  exact ⟨hl, by rw [loopDefect,hl]; exact sub_eq_zero.mpr hs⟩

theorem spatial_measurable (hΩ : IsOpen Ω) (q : ℕ) :
    MeasurableSet (spatial Ω q) := by
  let S := {p : BorelFlight.Data d × ℝ |
    (BorelFlight.read p.1).t q ≤ p.2 ∧ (BorelFlight.read p.1).atFlight q p.2 = p.1.1.1}
  let U := {p : BorelFlight.Data d × ℝ | p.2 < (BorelFlight.read p.1).t (q+1)}
  have hS : IsClosed S :=
    (isClosed_le ((BorelFlight.time_cont q).comp continuous_fst) continuous_snd).inter
      (isClosed_eq (BorelFlight.line_cont q) (by fun_prop))
  have hU : IsOpen U := isOpen_lt continuous_snd ((BorelFlight.time_cont (q+1)).comp continuous_fst)
  convert BorelFlight.project_regular hΩ (BorelFlight.project_mixed hS hU) using 1
  ext z
  constructor
  · rintro ⟨o,ho,s,⟨hl,hr⟩,he⟩
    exact ⟨o,ho,s,⟨hl,he⟩,hr⟩
  · rintro ⟨o,ho,s,⟨hl,he⟩,hr⟩
    exact ⟨o,ho,s,⟨hl,hr⟩,he⟩

theorem spatial_return (hΩ : Domain Ω) {q : ℕ} (hq : 1 ≤ q)
    (h : z ∈ spatial Ω q) : Returns Ω z false := by
  obtain ⟨o,ho,s,hs,hx⟩ := h
  have hp : 0 < s := ho.2.2.1.trans_le
    ((ho.mono.monotone (by exact_mod_cast hq : (1 : ℤ) ≤ q)).trans hs.1)
  refine ⟨univ,o.curve Ω,ho.generalized hΩ,s,mem_univ _,hp,?_,by simp⟩
  rw [Orbit.curve,ho.idx_eq hs]
  exact hx

theorem spatial_inclusion (hΩ : Domain Ω) :
    {z | Returns Ω z false} ⊆ singular Ω ∪ ⋃ q : ℕ, spatial Ω (q+1) := by
  intro z hz
  obtain ⟨I,γ,hγ,s,hs,ht,hx,_⟩ := hz
  by_cases h : ∃ o, Regular Ω z o
  · obtain ⟨o,ho⟩ := h
    obtain ⟨i,hi⟩ := ho.cover s
    have he := ho.agrees hΩ I γ hγ s hs i hi.1 hi.2
    have hy : o.atFlight i s = z.1 := (congrArg Prod.fst he).symm.trans hx
    have hp := ho.return_index_pos ht hi hy
    refine Or.inr (mem_iUnion.mpr ⟨i.toNat-1,o,ho,s,?_⟩)
    rw [show ((i.toNat-1+1 : ℕ) : ℤ) = i by omega]
    exact ⟨hi,hy⟩
  · exact Or.inl ⟨hγ.2.2.1,h⟩

/-- Outer nullity is equivalent to the countable family of regular
spatial-return nullities once singular trajectories are negligible. -/
theorem loops_iff_spatial (hΩ : Domain Ω) (hs : liouville Ω (singular Ω) = 0) :
    Loops Ω ↔ ∀ q : ℕ, 1 ≤ q → liouville Ω (spatial Ω q) = 0 := by
  constructor
  · intro h q hq
    exact measure_mono_null (fun _ hz => spatial_return hΩ hq hz) h.1
  · intro h
    apply loops_of_outer_null
    exact measure_mono_null (spatial_inclusion hΩ)
      (measure_union_null hs (measure_iUnion_null fun q => h (q+1) (by omega)))

namespace Variation

theorem perpendicular {v : V d} (hd : 2 ≤ d) (hv : ‖v‖ = 1) :
    ∃ w : V d, w ≠ 0 ∧ ⟪w,v⟫ = 0 := by
  have h : ∃ i, v i ≠ 0 := by
    by_contra! h
    have hz : v = 0 := by ext i; exact h i
    simp [hz] at hv
  obtain ⟨i,hi⟩ := h
  have : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    omega)
  obtain ⟨j,hj⟩ := exists_ne i
  refine ⟨v i • axis j - v j • axis i,?_,?_⟩
  · intro he
    have hh := congrArg (fun w : V d => w j) he
    simp [axis,hj,hi] at hh
  · rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    simp [axis,EuclideanSpace.inner_single_left,mul_comm]

/-- Vertical/horizontal specialization of the two-form identity in
Section 3.3. Fv and Fx are the two derivatives of the projected defect. -/
def SymplecticTest (v : V d) (Du Xu Fv Fx : V d →L[ℝ] V d) : Prop :=
  ∀ w : V d, ⟪w,v⟫ = 0 → ∀ y : V d,
    ⟪Du w - w,y⟫ = ⟪Fv w,Xu y⟫ - ⟪Fx y,Du w⟫

theorem test_at_critical {u v : V d} (hd : 2 ≤ d) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {Du Xu Fv Fx : V d →L[ℝ] V d}
    (ht : SymplecticTest v Du Xu Fv Fx)
    (hunit : ∀ w : V d, ⟪w,v⟫ = 0 → ⟪Du w,u⟫ = 0)
    (hv0 : ∀ w : V d, ⟪w,v⟫ = 0 → Fv w = 0) (hx0 : Fx = 0) :
    u = v ∨ (u = -v ∧ ∃ w : V d, ⟪w,v⟫ = 0 ∧ Du w + w ≠ 0) := by
  have hid : ∀ w : V d, ⟪w,v⟫ = 0 → Du w = w := by
    intro w hw
    have he := ht w hw (Du w - w)
    rw [hv0 w hw,hx0,zero_apply,inner_zero_left,inner_zero_left,
      sub_zero,inner_self_eq_zero] at he
    exact sub_eq_zero.mp he
  have hn : ⟪v,v⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hv,one_pow]
  have hp := tang_orthogonal hn u
  have htu := hunit (tang v u) hp
  rw [hid _ hp] at htu
  have hz : tang v u = 0 := by
    suffices ⟪tang v u,tang v u⟫ = 0 from inner_self_eq_zero.mp this
    nth_rw 2 [tang]
    rw [inner_sub_right,real_inner_smul_right,hp,htu,mul_zero,sub_zero]
  have coeff : ⟪u,v⟫ ^ 2 = 1 := by
    have he := tang_norm hu hn
    rw [hz,norm_zero] at he
    linarith
  have hs := sub_eq_zero.mp hz
  rcases sq_eq_one_iff.mp coeff with h | h
  · left
    simpa only [h,one_smul] using hs
  · right
    obtain ⟨w,hw,hwv⟩ := perpendicular hd hv
    refine ⟨by simpa only [h,neg_one_smul] using hs,w,hwv,?_⟩
    rw [hid _ hwv,← two_smul ℝ]
    exact smul_ne_zero (by norm_num) hw

end Variation

end Weyl

