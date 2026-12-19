module
public import TwoTermWeylLawLean.R9Ivrii.Constancy
public import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.Ring

/-! ## Recovery of the orientation from a nonzero constant action (§1.3)

The ambient field can be any field containing the real series ring. In particular
the argument does not need an ordering on a complexified fraction field.
The subfield only needs the unnormalized input direction, the marked positions,
the individual graph jets, and constants. No unit direction is assumed rational.
-/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal
variable {n q : ℕ} {P : Path n} {g : Motion n}
variable {K : Type} [Field K] {ι : R n →+* K} {L : Subfield K} {x : K}

def Graph.jet (G : Graph n) (p : V n) (is : List (Fin n)) : R n :=
  subst (G.arg p) (is.foldr (fun i f => pderiv i f) G.height)

structure ContainsMarks (ι : R n →+* K) (L : Subfield K) (q : ℕ) (P : Path n) : Prop where
  constants : ∀ r : ℝ, ι (C r) ∈ L
  position : ∀ i < q, ∀ j, ι (P.p (i+1) j) ∈ L
  jets : ∀ i < q, ∀ is, ι ((P.graph i).jet (P.p (i+1)) is) ∈ L

def Scaled (ι : R n →+* K) (L : Subfield K) (x : K) (u : V n) : Prop :=
  ∀ j, x * ι (u j) ∈ L

theorem ContainsMarks.normal (m : ContainsMarks ι L q P) {i : ℕ} (hi : i < q) (j : Axis n) :
    ι ((P.graph i).normal (P.p (i+1)) j) ∈ L := by
  unfold Graph.normal
  cases (P.graph i).axes.symm j with
  | none => simpa only [map_one] using L.one_mem
  | some k =>
    rw [map_neg]
    exact L.neg_mem (m.jets i hi [k])

theorem scaled_dot {u v : V n} (hu : Scaled ι L x u) (hv : ∀ j, ι (v j) ∈ L) :
    x * ι (u ⬝ᵥ v) ∈ L := by
  simp only [dotProduct, map_sum, Finset.mul_sum, map_mul, ← mul_assoc]
  exact L.sum_mem fun j _ => L.mul_mem (hu j) (hv j)

/-- Division only uses the nonzero squared normal of a transverse step. -/
theorem propagate_normals (inj : Function.Injective ι) (h : Valid q P)
    (m : ∀ i < q, ∀ j, ι ((P.graph i).normal (P.p (i+1)) j) ∈ L)
    (start : Scaled ι L x (P.u 0)) {i : ℕ} (hi : i ≤ q) : Scaled ι L x (P.u i) := by
  induction i with
  | zero => exact start
  | succ i ih =>
    have prev := ih (Nat.le_of_succ_le hi)
    let N := (P.graph i).normal (P.p (i+1))
    have hn : ∀ j, ι (N j) ∈ L := m i hi
    have hn2 : ι (N ⬝ᵥ N) ∈ L := by
      simp only [dotProduct, map_sum, map_mul]
      exact L.sum_mem fun j _ => L.mul_mem (hn j) (hn j)
    have hn0 : ι (N ⬝ᵥ N) ≠ 0 :=
      fun hz => normal_sq_ne h hi (inj (hz.trans (map_zero ι).symm))
    intro j
    have he := congrArg ι (congrFun (h.reflection i hi) j)
    change ι ((N ⬝ᵥ N) * (P.u i j - P.u (i+1) j)) =
      ι ((2 * (P.u i ⬝ᵥ N)) * N j) at he
    simp only [map_mul, map_sub, map_ofNat] at he
    have eq : x * ι (P.u (i+1) j) = x * ι (P.u i j) -
        2 * (x * ι (P.u i ⬝ᵥ N)) * ι (N j) / ι (N ⬝ᵥ N) := by
      apply (eq_sub_iff_add_eq).mpr
      rw [add_comm, ← eq_sub_iff_add_eq, div_eq_iff hn0]
      calc
        _ = x * (2 * ι (P.u i ⬝ᵥ N) * ι (N j)) := by ring
        _ = _ := by rw [← he]; ring
    rw [eq]
    exact L.sub_mem (prev j) (L.div_mem (L.mul_mem (L.mul_mem (by
      simpa only [one_add_one_eq_two] using L.add_mem L.one_mem L.one_mem)
        (scaled_dot prev hn)) (hn j)) hn2)

theorem propagate (inj : Function.Injective ι) (h : Valid q P) (m : ContainsMarks ι L q P)
    (start : Scaled ι L x (P.u 0)) {i : ℕ} (hi : i ≤ q) : Scaled ι L x (P.u i) :=
  propagate_normals inj h (fun _ h' => m.normal h') start hi

theorem scaled_action (inj : Function.Injective ι) (h : Valid q P) (m : ContainsMarks ι L q P)
    (start : Scaled ι L x (P.u 0)) (hi : IdentityOnLines q P g) :
    x * ι (action q P g) ∈ L := by
  rw [action, hi.1, map_sub, mul_sub, map_sum, Finset.mul_sum]
  refine L.sub_mem (L.sum_mem ?_) (scaled_dot start (fun j => m.constants (g.t j)))
  intro i hi'
  have hil := Finset.mem_range.mp hi'
  refine scaled_dot ?_ (m.position i hil)
  intro j
  rw [Pi.sub_apply, map_sub, mul_sub]
  exact L.sub_mem (propagate inj h m start (Nat.le_of_lt hil) j)
    (propagate inj h m start hil j)

/-- A nonzero action recovers the entire scale factor in the field. -/
theorem recover_scale (inj : Function.Injective ι) (h : Valid q P) (m : ContainsMarks ι L q P)
    (start : Scaled ι L x (P.u 0)) (hi : IdentityOnLines q P g)
    (hn : action q P g ≠ 0) : x ∈ L := by
  have ha : ι (action q P g) ∈ L := by
    rw [action_constant h hi]
    exact m.constants _
  have hz : ι (action q P g) ≠ 0 := fun h0 => hn (inj (h0.trans (map_zero ι).symm))
  simpa only [mul_div_cancel_right₀ _ hz] using L.div_mem (scaled_action inj h m start hi) ha

def normClassRep (ι : R n →+* K) (x : K) (u : V n) : K :=
  ∑ j, (x * ι (u j)) ^ 2

theorem normClassRep_eq {u : V n} (hu : u ⬝ᵥ u = 1) :
    normClassRep ι x u = x ^ 2 := by
  have hm := congrArg ι hu
  simp only [dotProduct, map_sum, map_mul, map_one] at hm
  simp only [normClassRep, mul_pow, ← Finset.mul_sum]
  simp only [sq, hm, mul_one]

theorem square_of_nonzero_action (inj : Function.Injective ι) (h : Valid q P)
    (m : ContainsMarks ι L q P) (start : Scaled ι L x (P.u 0))
    (hi : IdentityOnLines q P g) (hn : action q P g ≠ 0) :
    ∃ y ∈ L, normClassRep ι x (P.u 0) = y ^ 2 :=
  ⟨x, recover_scale inj h m start hi hn, normClassRep_eq (h.unit 0 (Nat.zero_le _))⟩

/-- Direction chart normalized by component b. The subfield generated by the
ray and the marked jets satisfies these hypotheses. The no-square premise
is the point where the reduced-word analysis in §§12–18 is still required. -/
theorem zero_of_orientation_obstruction (inj : Function.Injective ι)
    (h : Valid q P) (m : ContainsMarks ι L q P) (hi : IdentityOnLines q P g)
    (b : Axis n) (hb : constantCoeff (P.u 0 b) ≠ 0)
    (slopes : ∀ j, ι (P.u 0 j) / ι (P.u 0 b) ∈ L)
    (obstruction : ¬ ∃ y ∈ L, (∑ j, (ι (P.u 0 j) / ι (P.u 0 b)) ^ 2) = y ^ 2) :
    action q P g = 0 := by
  have h0 : ι (P.u 0 b) ≠ 0 := by
    intro he
    have hz := inj (he.trans (map_zero ι).symm)
    exact hb (by rw [hz, map_zero])
  have he (j : Axis n) :
      (ι (P.u 0 b))⁻¹ * ι (P.u 0 j) = ι (P.u 0 j) / ι (P.u 0 b) := by
    apply (eq_div_iff h0).mpr
    rw [mul_right_comm, inv_mul_cancel₀ h0, one_mul]
  have hs : Scaled ι L (ι (P.u 0 b))⁻¹ (P.u 0) := fun j => he j ▸ slopes j
  by_contra hn
  apply obstruction
  simpa only [normClassRep, he] using square_of_nonzero_action inj h m hs hi hn

end Ivrii.Formal
