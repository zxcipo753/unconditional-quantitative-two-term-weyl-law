module

public import TwoTermWeylLawLean.JetCoordinatesLimit
public import TwoTermWeylLawLean.JetThreeObstruction

@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Weyl.Jet.Infinite

variable {d q k : ℕ}

/-- Exact autonomous differential equations over a domain with a
field-valued center. The last edge closes cyclically. The incoming
parameters are specified by joint independence, without a chart. -/
structure Path (d q : ℕ) {A K : Type} [CommRing A] [Algebra ℚ A] [_root_.Field K]
    [LinearOrder K] [IsStrictOrderedRing K]
    (D : Fin (2*(d-1)) → Derivation ℚ A A) (e : A →+* K) where
  P : ℕ → Fin d → A
  u : ℕ → Fin d → A
  l : ℕ → A
  commute : ∀ i j x, D i (D j x) = D j (D i x)
  unit : ∀ i ≤ q, ∑ b, u i b * u i b = 1
  close : u q = u 0
  edge : ∀ i ∈ Icc 1 q, ∀ b, P (if i = q then 1 else i+1) b - P i b = l i * u i b
  normal : ∀ i ∈ Icc 1 q, ∀ a, ∑ b, (u (i-1) b - u i b) * D a (P i b) = 0
  length_pos : ∀ i ∈ Icc 1 q, 0 < e (l i)
  turn : ∀ i ∈ Icc 1 q, 0 < e (∑ b, (u (i-1) b - u i b)*(u (i-1) b - u i b))
  joint : ∀ x : Fin (2*(d-1)) → K, (∀ b, ∑ a, x a * e (D a (P 1 b)) = 0) →
    (∀ b, ∑ a, x a * e (D a (u 0 b)) = 0) → x = 0

def obstructed (d q : ℕ) : Prop :=
  ∀ {A K : Type} [CommRing A] [Algebra ℚ A] [IsDomain A] [_root_.Field K]
    [LinearOrder K] [IsStrictOrderedRing K]
    (D : Fin (2*(d-1)) → Derivation ℚ A A) (e : A →+* K), IsEmpty (Path d q D e)

theorem trials (h : ¬ (failures d q).Nonempty) :
    ∃ T : ℕ → Trial d, ∀ n, Germs q (n+2) (T n) ∧
      (∀ i ≤ q, ContDiff ℝ ∞ ((T n).u i)) ∧
      (∀ i ∈ Icc 1 q, ContDiff ℝ ∞ ((T n).P i)) ∧
      (∀ i ∈ Icc 1 q, ContDiff ℝ ∞ ((T n).l i)) := by
  let good := fun (n : ℕ) (t : Trial d) => Germs q (n+2) t ∧
    (∀ i ≤ q, ContDiff ℝ ∞ (t.u i)) ∧ (∀ i ∈ Icc 1 q, ContDiff ℝ ∞ (t.P i)) ∧
    (∀ i ∈ Icc 1 q, ContDiff ℝ ∞ (t.l i))
  suffices ∀ n, ∃ t, good n t from Classical.skolem.mp this
  intro n
  have hn : feasible d q (n+2) := by
    by_contra hf
    exact h ⟨n+2,by omega,hf⟩
  obtain ⟨T,ha,hb,hu,hc,hs,ht,hz,hi,hv⟩ := hn
  have hU := fun i h => (hu i h).1.smooth
  have hP := fun i h => (hv i h).1.smooth
  have hL := fun i h => (hv i h).2.1.smooth
  exact ⟨T,⟨ha.smooth.contDiffAt,hb.smooth.contDiffAt,fun i h => (hU i h).contDiffAt,
    fun i h => (hP i h).contDiffAt,fun i h => (hL i h).contDiffAt,
    fun i h => (hu i h).2,hc,hs,ht,hz,hi,fun i h => (hv i h).2.2.1,
    fun i h => (hv i h).2.2.2.1,fun i h => (hv i h).2.2.2.2.1,
    fun i h => (hv i h).2.2.2.2.2.1⟩,hU,hP,hL⟩

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem path_of_unbounded (hq : 1 ≤ q) (h : ¬ (failures d q).Nonempty) :
    Nonempty (Path d q seriesD (coeff (2*(d-1)))) := by
  classical
  obtain ⟨T,hT⟩ := trials h
  let m := 2*(d-1)
  let U := fun i n => (T n).u i
  let P := fun i n => (T n).P i
  have hu (i) (hi : i ≤ q) (n) : ContDiff ℝ ∞ (U i n) := (hT n).2.1 i hi
  have hp (i) (hi : i ∈ Icc 1 q) (n) : ContDiff ℝ ∞ (P i n) := (hT n).2.2.1 i hi
  let u : ℕ → Fin d → smooth m := fun i =>
    if hi : i ≤ q then component (U i) (hu i hi) else 0
  let p : ℕ → Fin d → smooth m := fun i =>
    if hi : i ∈ Icc 1 q then component (P i) (hp i hi) else 0
  let l : ℕ → smooth m := fun i => if hi : i ∈ Icc 1 q then
    ⟨fun n => (T n).l i,fun n => (hT n).2.2.2 i hi⟩ else 0
  have ue (i) (hi : i ≤ q) (n x b) : (u i b).val n x = (T n).u i x b := by
    unfold u; rw [dite_eq_left hi]; rfl
  have pe (i) (hi : i ∈ Icc 1 q) (n x b) : (p i b).val n x = (T n).P i x b := by
    unfold p; rw [dite_eq_left hi]; rfl
  have le (i) (hi : i ∈ Icc 1 q) (n x) : (l i).val n x = (T n).l i x := by
    unfold l; rw [dite_eq_left hi]
  have je (i) (hi : i ∈ Icc 1 q) (n x b) :
      (u (i-1) b - u i b).val n x = (T n).jump i x b :=
    congrArg₂ (· - ·) (ue _ ((Nat.sub_le i 1).trans hi.2) n x b) (ue i hi.2 n x b)
  refine ⟨⟨fun i b => series m (p i b),fun i b => series m (u i b),
    fun i => series m (l i),series_commute,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    simp only [← map_mul,← map_sum]
    rw [← map_one (series m)]
    apply scalar_eq
    intro j
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [show (∑ b, u i b * u i b : smooth m).val n = fun x => ⟪U i n x,U i n x⟫ from
      funext fun x => sum_dot _ _ n x _ _ (ue i hi n x) (ue i hi n x)]
    exact ((hT n).1.unit i hi).lower (by omega)
  · funext b
    exact coordinate_eq _ _ (hu q le_rfl) (hu 0 (Nat.zero_le _)) b
      (fun n x => ue _ le_rfl n x b) (fun n x => ue _ (Nat.zero_le _) n x b)
      (fun j => (eventually_ge_atTop j).mono fun n hn => (hT n).1.close.lower (by omega))
  · intro i hi b
    rw [← map_sub,← map_mul]
    have hn := cyclic_mem hi
    refine coordinate_eq _ _ (fun n => (hp _ hn n).sub (hp i hi n))
      (fun n => ((hT n).2.2.2 i hi).smul (hu i hi.2 n)) b ?_ ?_ ?_
    · intro n x
      exact congrArg₂ (· - ·) (pe _ hn n x b) (pe _ hi n x b)
    · intro n x
      exact congrArg₂ (· * ·) (le i hi n x) (ue i hi.2 n x b)
    · intro j
      filter_upwards [eventually_ge_atTop j] with n hj
      exact ((hT n).1.edge i hi).lower (by omega)
  · intro i hi a
    simp only [m,series,seriesD,diff_proj,← map_sub,← map_mul,← map_sum]
    rw [← map_zero (proj delta (center m))]
    apply scalar_eq
    intro j
    filter_upwards [eventually_ge_atTop j] with n hj
    have he (x : Lines d) (b) : (delta a (p i b)).val n x =
        fderiv ℝ ((T n).P i) x (axis a) b := by
      unfold p; rw [dite_eq_left hi]; exact component_D _ _ _ _ _ _
    rw [show (∑ b, (u (i-1) b - u i b) * delta a (p i b) : smooth m).val n =
        fun x => ⟪(T n).jump i x,fderiv ℝ ((T n).P i) x (axis a)⟫ from
      funext fun x => sum_dot _ _ n x _ _ (je i hi n x) (he x)]
    exact ((hT n).1.normal i hi a).lower (by omega)
  · intro i hi
    change Hyperreal.ofSeq (fun _ => 0) < Hyperreal.ofSeq (fun n => (l i).val n 0)
    exact Hyperreal.ofSeq_lt_ofSeq.mpr (Eventually.of_forall fun n => by
      rw [le i hi]; exact (hT n).1.pos i hi)
  · intro i hi
    simp only [← map_sub,← map_mul,← map_sum]
    let j := fun b => u (i-1) b - u i b
    change Hyperreal.ofSeq (fun _ => 0) <
      Hyperreal.ofSeq (fun n => (∑ b, j b * j b : smooth m).val n 0)
    apply Hyperreal.ofSeq_lt_ofSeq.mpr
    apply Eventually.of_forall
    intro n
    rw [sum_dot j j n 0 _ _ (je i hi n 0) (je i hi n 0),real_inner_self_eq_norm_sq]
    exact (hT n).1.jump i hi
  · intro x h₁ h₂
    have h1 : 1 ∈ Icc 1 q := ⟨le_rfl,hq⟩
    simp only [m,series,seriesD,coeff,diff_proj,eval_proj,p,u,dite_eq_left h1,
      dite_eq_left (Nat.zero_le q)] at h₁ h₂
    exact joint_limit (hp 1 h1) (hu 0 (Nat.zero_le _))
      (fun n => ((hT n).1.contacts hq (by omega)).initial) x h₁ h₂

theorem failure_of_obstructed (hq : 1 ≤ q) (ho : obstructed d q) :
    (failures d q).Nonempty := by
  by_contra h
  have : IsDomain (Series (2*(d-1))) := core_domain delta (center _)
  exact (ho seriesD (coeff _)).false (path_of_unbounded hq h).some

end Weyl.Jet.Infinite
