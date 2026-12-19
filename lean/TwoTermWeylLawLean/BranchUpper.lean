module

public import TwoTermWeylLawLean.BranchBounds

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

variable {d q n : ℕ}

theorem two_sqrt_le_add_one (d : ℕ) : 2 * Real.sqrt d ≤ (d : ℝ) + 1 := by
  have hsq : 0 ≤ (Real.sqrt d - 1) ^ 2 := sq_nonneg _
  have hd : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  nlinarith

theorem box_u0_bound (hd : 2 ≤ d) (q n : ℕ) :
    ∃ C E : ℕ, 1 ≤ C ∧ ∀ U : ℝ, ((100 + d + q + n : ℕ) : ℝ) ≤ U →
      ∀ T : Branch d, box T q n U →
        ∀ j : Fin d, bounded (fun w => T.u 0 w j) T.z (n+1) ((C : ℝ) * U ^ E) := by
  obtain ⟨C0,hC0,hinit⟩ := initial_compact_bound hd (n + 1)
  obtain ⟨C,E,hC,hcomp⟩ := compBound_poly (d - 1) (n + 1) C0 0 1 1 (by omega) hC0 le_rfl
  refine ⟨C,E,hC,fun U hU T hB j => ?_⟩
  have hU1 : 1 ≤ U := le_trans (by exact_mod_cast (show 1 ≤ 100 + d + q + n by omega)) hU
  have h2d : 2 * Real.sqrt d ≤ U := by
    have h1 := two_sqrt_le_add_one d
    have h2 : (d : ℝ) + 1 ≤ ((100 + d + q + n : ℕ) : ℝ) := by
      push_cast; linarith
    linarith
  have hsl : ∀ a : Fin (d - 1), bounded (fun w => slopeMap d w a) T.z (n+1) U := fun a => by
    have heq : (fun w => slopeMap d w a) = fun w => slope d w a :=
      funext fun w => by rw [slope_eq]
    rw [heq]
    exact bounded_slope T.z (hB.2.1.trans h2d) hU1 a (n + 1)
  have hinit_s : ContDiffAt ℝ ∞ (fun η : V (d-1) => initial (d := d) η j) (slopeMap d T.z) :=
    ((EuclideanSpace.proj j).contDiff.comp (initial_smooth (by omega))).contDiffAt
  have hinit_b : bounded (fun η => initial (d := d) η j) (slopeMap d T.z) (n+1) (C0 : ℝ) := by
    rw [← slope_eq]
    exact hinit (slope d T.z) hB.2.1 j
  have hcb := bounded_comp (by omega) hinit_s (slopeMap d).contDiff.contDiffAt
    (by positivity) hU1 hinit_b hsl
  have hev : (fun w => T.u 0 w j) =ᶠ[𝓝 T.z] fun w => initial (d := d) (slopeMap d w) j :=
    hB.2.2.1.mono fun w hw => by dsimp only; rw [hw,slope_eq]
  refine (bounded_congr hev).mpr (bounded_mono ?_ hcb)
  simpa using hcomp U hU1

theorem box_prefix_bounds (hd : 2 ≤ d) (q n : ℕ) :
    ∀ k ≤ q, ∃ C E : ℕ, 1 ≤ C ∧ ∀ U : ℝ, ((100 + d + q + n : ℕ) : ℝ) ≤ U →
      ∀ T : Branch d, box T q n U →
        (∀ i < k, bounded (T.l i) T.z (n+1) ((C : ℝ) * U ^ E)) ∧
        (∀ i ∈ Icc 1 k, ∀ j : Fin d, bounded (fun w => T.P i w j) T.z (n+1) ((C : ℝ) * U ^ E)) ∧
        (∀ i ≤ k, ∀ j : Fin d, bounded (fun w => T.u i w j) T.z (n+1) ((C : ℝ) * U ^ E)) := by
  intro k hk
  induction k with
  | zero =>
    obtain ⟨C0,E0,hC0,hu0⟩ := box_u0_bound hd q n
    refine ⟨C0,E0,hC0,fun U hU T hB => ⟨fun i hi => by omega,fun i hi => by
      have := hi.1; have := hi.2; omega,fun i hi j => ?_⟩⟩
    have : i = 0 := Nat.le_zero.mp hi
    subst i
    exact hu0 U hU T hB j
  | succ k ih =>
    obtain ⟨C,E,hC,hprev⟩ := ih (Nat.le_of_succ_le hk)
    let CQ := max C 1
    let EQ := max E 1
    have hCQ : 1 ≤ CQ := le_max_right _ _
    have hQ : ∀ U : ℝ, ((100 + d + q + n : ℕ) : ℝ) ≤ U → ∀ T : Branch d, box T q n U →
        ∀ j : Fin d, bounded (fun w => (if k + 1 = 1 then position d w else T.P (k + 1 - 1) w) j)
          T.z (n+1) ((CQ : ℝ) * U ^ EQ) := by
      intro U hU T hB j
      have hU1 : 1 ≤ U := le_trans (by exact_mod_cast (show 1 ≤ 100 + d + q + n by omega)) hU
      cases k with
      | zero =>
        simp only [zero_add,ite_true]
        refine bounded_mono ?_ (bounded_position T.z hB.1 hU1 j (n + 1))
        have hC1 : (1 : ℝ) ≤ (CQ : ℝ) := by exact_mod_cast hCQ
        have hE1 : U ≤ U ^ EQ := by
          calc U = U ^ 1 := (pow_one U).symm
          _ ≤ U ^ EQ := pow_le_pow_right₀ hU1 (le_max_right _ _)
        nlinarith
      | succ k' =>
        have hne : k' + 1 + 1 ≠ 1 := by omega
        simp only [hne,ite_false,Nat.add_sub_cancel]
        refine bounded_mono ?_ ((hprev U hU T hB).2.1 (k' + 1) ⟨Nat.succ_pos _,le_rfl⟩ j)
        exact mul_le_mul (by exact_mod_cast le_max_left C 1)
          (pow_le_pow_right₀ hU1 (le_max_left E 1)) (by positivity) (by positivity)
    have hQs : ∀ U : ℝ, ((100 + d + q + n : ℕ) : ℝ) ≤ U → ∀ T : Branch d, box T q n U →
        ContDiffAt ℝ ∞ (fun w => if k + 1 = 1 then position d w else T.P (k + 1 - 1) w) T.z := by
      intro U _ T hB
      cases k with
      | zero =>
        simp only [zero_add,ite_true]
        have : position d = posMap d := funext position_eq
        rw [this]
        exact (posMap d).contDiff.contDiffAt
      | succ k' =>
        have hne : k' + 1 + 1 ≠ 1 := by omega
        simp only [hne,ite_false,Nat.add_sub_cancel]
        exact (hB.2.2.2 (k' + 1) ⟨Nat.succ_pos _,by omega⟩).2.2.2.2.2.2.2.2.1
    have hu : ∀ U : ℝ, ((100 + d + q + n : ℕ) : ℝ) ≤ U → ∀ T : Branch d, box T q n U →
        ∀ j : Fin d, bounded (fun w => T.u (k + 1 - 1) w j) T.z (n+1) ((C : ℝ) * U ^ E) := by
      intro U hU T hB j
      rw [Nat.add_sub_cancel]
      exact (hprev U hU T hB).2.2 k le_rfl j
    obtain ⟨Cl,El,CP,EP,Cu',Eu',hCl,hCP,hCu',hstep⟩ :=
      box_step_all hd (k + 1) ⟨Nat.succ_pos _,hk⟩ CQ EQ C E hCQ hC hQ hu hQs
    let C' := max C (max Cl (max CP Cu'))
    let E' := max E (max El (max EP Eu'))
    have hC' : 1 ≤ C' := hC.trans (le_max_left _ _)
    refine ⟨C',E',hC',fun U hU T hB => ?_⟩
    have hU1 : 1 ≤ U := le_trans (by exact_mod_cast (show 1 ≤ 100 + d + q + n by omega)) hU
    have hp := hprev U hU T hB
    have hs := hstep U hU T hB
    have lift : ∀ {f : Input d → ℝ} {c0 e0 : ℕ}, c0 ≤ C' → e0 ≤ E' →
        bounded f T.z (n+1) ((c0 : ℝ) * U ^ e0) →
        bounded f T.z (n+1) ((C' : ℝ) * U ^ E') := fun hc he hb =>
      bounded_mono (mul_le_mul (by exact_mod_cast hc) (pow_le_pow_right₀ hU1 he)
        (by positivity) (by positivity)) hb
    refine ⟨fun i hi => ?_,fun i hi j => ?_,fun i hi j => ?_⟩
    · by_cases hik : i = k
      · subst i
        have h1 := hs.1
        rw [Nat.add_sub_cancel] at h1
        exact lift ((le_max_left _ _).trans (le_max_right _ _))
          ((le_max_left _ _).trans (le_max_right _ _)) h1
      · exact lift (le_max_left _ _) (le_max_left _ _) (hp.1 i (by omega))
    · by_cases hik : i = k + 1
      · subst i
        exact lift (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (hs.2.1 j)
      · exact lift (le_max_left _ _) (le_max_left _ _) (hp.2.1 i ⟨hi.1,by have := hi.2; omega⟩ j)
    · by_cases hik : i = k + 1
      · subst i
        exact lift (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (hs.2.2 j)
      · exact lift (le_max_left _ _) (le_max_left _ _) (hp.2.2 i (by omega) j)

/-- Part (i) of `Jet.exponents`: every output function of a box configuration
has all coordinate-wise derivatives through order `n + 1` bounded by `U ^ A` for an
explicit exponent `A` depending only on `d, q, n`. -/
theorem box_upper_exponent (hd : 2 ≤ d) (hq : 1 ≤ q) (n : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ U : ℝ, ((100 + d + q + n : ℕ) : ℝ) ≤ U →
      ∀ T : Branch d, box T q n U →
        ∀ f ∈ outputs T q, bounded f T.z (n+1) (U ^ A) := by
  obtain ⟨C,E,hC,hpre⟩ := box_prefix_bounds hd q n q le_rfl
  let Ccl := d * (2 ^ (n + 1) * (2 * C) * C)
  let Ecl := E + E
  let Cdef2 := 2 * C + 2 ^ (n + 1) * Ccl * C
  let Edef2 := max E (Ecl + E)
  let Call := max C (max (2 * C) (max Ccl Cdef2))
  let Eall := max E (max Ecl Edef2)
  let A := max 1 (Call + Eall)
  refine ⟨A,le_max_left _ _,fun U hU T hB f hf => ?_⟩
  have hU2 : 2 ≤ U := le_trans (by exact_mod_cast (show 2 ≤ 100 + d + q + n by omega)) hU
  have hU1 : 1 ≤ U := by linarith
  have hp := hpre U hU T hB
  have hP1_s := (hB.2.2.2 1 ⟨le_rfl,hq⟩).2.2.2.2.2.2.2.2.1
  have hPq_s := (hB.2.2.2 q ⟨hq,le_rfl⟩).2.2.2.2.2.2.2.2.1
  have hu0_s := hB.u_smooth (by omega) 0 (Nat.zero_le _)
  have huq_s := hB.u_smooth (by omega) q le_rfl
  have hcl_s := hB.closing_smooth (by omega) hq
  have hcl_b : bounded (T.closing q) T.z (n+1) ((Ccl : ℝ) * U ^ Ecl) := by
    have hsum := bounded_sum Finset.univ
      (fun j w => (T.P 1 w j - T.P q w j) * T.u q w j)
      (fun _ => 2 ^ (n + 1) * ((C : ℝ) * U ^ E + (C : ℝ) * U ^ E) * ((C : ℝ) * U ^ E))
      (fun j _ => ((coord_smooth hP1_s j).sub (coord_smooth hPq_s j)).mul (coord_smooth huq_s j))
      (fun j _ => bounded_mul ((coord_smooth hP1_s j).sub (coord_smooth hPq_s j))
        (coord_smooth huq_s j)
        (bounded_sub (coord_smooth hP1_s j) (coord_smooth hPq_s j)
          (hp.2.1 1 ⟨le_rfl,hq⟩ j) (hp.2.1 q ⟨hq,le_rfl⟩ j))
        (hp.2.2 q le_rfl j))
    have heq : T.closing q = fun w => ∑ j : Fin d, (T.P 1 w j - T.P q w j) * T.u q w j := by
      funext w
      unfold Branch.closing
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct,star_trivial,PiLp.sub_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    rw [heq]
    refine bounded_mono (le_of_eq ?_) hsum
    simp only [Ccl,Ecl]; push_cast; rw [pow_add U]; ring
  have toA : ∀ {g : Input d → ℝ} {c0 e0 : ℕ}, c0 ≤ Call → e0 ≤ Eall →
      bounded g T.z (n+1) ((c0 : ℝ) * U ^ e0) → bounded g T.z (n+1) (U ^ A) := fun {g c0 e0} hc he hb => by
    refine bounded_mono ?_ hb
    calc
      (c0 : ℝ) * U ^ e0 ≤ (Call : ℝ) * U ^ Eall :=
        mul_le_mul (by exact_mod_cast hc) (pow_le_pow_right₀ hU1 he) (by positivity) (by positivity)
      _ ≤ U ^ (Call + Eall) := poly_const_le_pow hU2 Call Eall
      _ ≤ U ^ A := pow_le_pow_right₀ hU1 (le_max_right 1 _)
  rcases hf with ⟨i,hi,rfl⟩ | rfl | ⟨i,hi,j,rfl⟩ | ⟨i,hi,j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact toA (le_max_left _ _) (le_max_left _ _) (hp.1 i hi)
  · exact toA (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) hcl_b
  · exact toA (le_max_left _ _) (le_max_left _ _) (hp.2.1 i hi j)
  · exact toA (le_max_left _ _) (le_max_left _ _) (hp.2.2 i hi j)
  · have hsub := bounded_sub (coord_smooth huq_s j) (coord_smooth hu0_s j)
      (hp.2.2 q le_rfl j) (hp.2.2 0 (Nat.zero_le _) j)
    have h2 : (C : ℝ) * U ^ E + (C : ℝ) * U ^ E = ((2 * C : ℕ) : ℝ) * U ^ E := by
      push_cast; ring
    rw [h2] at hsub
    exact toA ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _) hsub
  · have hsub1 := bounded_sub (coord_smooth hP1_s j) (coord_smooth hPq_s j)
      (hp.2.1 1 ⟨le_rfl,hq⟩ j) (hp.2.1 q ⟨hq,le_rfl⟩ j)
    have hmul := bounded_mul hcl_s (coord_smooth huq_s j) hcl_b (hp.2.2 q le_rfl j)
    have hsub2 := bounded_sub ((coord_smooth hP1_s j).sub (coord_smooth hPq_s j))
      (hcl_s.mul (coord_smooth huq_s j)) hsub1 hmul
    have hdef2 : (fun w => (T.defect q w).2 j) =
        fun w => (T.P 1 w j - T.P q w j) - T.closing q w * T.u q w j := rfl
    rw [hdef2]
    refine toA (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) (bounded_mono ?_ hsub2)
    have h1 : (C : ℝ) * U ^ E + (C : ℝ) * U ^ E ≤ ((2 * C : ℕ) : ℝ) * U ^ Edef2 := by
      have hp1 : U ^ E ≤ U ^ Edef2 := pow_le_pow_right₀ hU1 (le_max_left _ _)
      push_cast
      nlinarith
    have h2 : 2 ^ (n+1) * ((Ccl : ℝ) * U ^ Ecl) * ((C : ℝ) * U ^ E) ≤
        ((2 ^ (n+1) * Ccl * C : ℕ) : ℝ) * U ^ Edef2 := by
      calc
        2 ^ (n+1) * ((Ccl : ℝ) * U ^ Ecl) * ((C : ℝ) * U ^ E)
            = ((2 ^ (n+1) * Ccl * C : ℕ) : ℝ) * U ^ (Ecl + E) := by
              push_cast; rw [pow_add]; ring
        _ ≤ ((2 ^ (n+1) * Ccl * C : ℕ) : ℝ) * U ^ Edef2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (le_max_right _ _)) (by positivity)
    have hsum : ((2 * C : ℕ) : ℝ) * U ^ Edef2 + ((2 ^ (n+1) * Ccl * C : ℕ) : ℝ) * U ^ Edef2 =
        (Cdef2 : ℝ) * U ^ Edef2 := by
      simp only [Cdef2]; push_cast; ring
    linarith

end Jet
end Weyl
