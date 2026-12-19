module
public import TwoTermWeylLawLean.R9Ivrii.GraphPosition
public import TwoTermWeylLawLean.R9Ivrii.CyclicStart

/-! ## Removing arbitrary individually nonalgebraic or planar ends from a marked orientation test -/

@[expose] public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q r : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

def PlaneOrNonalgebraic (G : Graph n) (p : V n) : Prop :=
  AlgebraicIndependent ℝ p ∨ (∀ j, ∃ x : ℝ, G.normal p j = C x)

theorem strip_nonalgebraic_ends (h : Valid q P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hr : r ≤ q)
    (hf : ∀ i, r ≤ i → i < q → PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c r P).toSubfield
    ∀ x ∈ pathField ℝ ι c q P, IsAlgebraic F x → x ∈ F := by
  intro ι F
  induction q,hr using Nat.le_induction with
  | base => exact fun _ hx _ => hx
  | succ q hq ih =>
    intro x hx hy
    apply ih (h.prefix (Nat.le_succ q)) (fun i h0 hi => hf i h0 (by omega)) x _ hy
    rcases hf q hq (Nat.lt_succ_self q) with ht|ht
    · exact nonalgebraic_step_closed L h he ha hc ht x hx
        (algebraic_mono (fun _ hz => path_mono ℝ ι c hq hz) hy)
    · exact (plane_step_eq L h he ha hc ht).le hx

theorem strip_nonalgebraic_orientation (h : Valid q P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hr : r ≤ q)
    (hf : ∀ i, r ≤ i → i < q → PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    let ι := algebraMap (R n) L
    scale ι (P.u 0) e ∈ pathField ℝ ι c q P →
    scale ι (P.u 0) e ∈ pathField ℝ ι c r P := by
  intro ι hx
  let F := (pathField ℝ ι c r P).toSubfield
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have hs : Scaled ι F (scale ι (P.u 0) e) (P.u 0) := fun j =>
    line_le_path (scale_rational_direction (K := ℝ) inj he (fun i => (ha i).1) j)
  apply strip_nonalgebraic_ends L h he ha hc hr hf _ hx
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  exact isAlgebraic_algebraMap (A := L) (⟨_,hs.square (h.unit 0 (Nat.zero_le q))⟩ : F)

variable {j : ℕ} {g : Motion n}

theorem nonlinear_algebraic_pair_required (hn : 1 ≤ n) (h : Valid q P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hj : j < q)
    (hf : ∀ i < q, i ≠ j → PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    let ι := algebraMap (R n) L
    scale ι (P.u 0) e ∉ pathField ℝ ι c q P := by
  intro ι hx
  have hh := strip_nonalgebraic_orientation (r := j+1) L h he ha hc hj
    (fun i hi hi' => hf i hi' (by omega)) hx
  have hv := h.prefix (show j+1 ≤ q from hj)
  obtain ⟨a,b,hb,hl,hd⟩ := h.full_at (j+1) hj
  have hr := (reversed_field L hv he ha hb hl).2.mp hh
  have hf' (i) (hi : 1 ≤ i) (hi' : i < j+1) :
      PlaneOrNonalgebraic ((P.back (j+1)).graph i) ((P.back (j+1)).p (i+1)) := by
    rw [P.back_contact hi']
    exact hf (j+1-(i+1)) (by omega) (by omega)
  have hh' := strip_nonalgebraic_orientation L hv.back hb hl hd (Nat.succ_pos j) hf' hr
  exact single_mark_nonsquare L hn (hv.back.prefix (Nat.succ_pos j)) hb hl hh'

theorem formal_single_algebraic_prefix (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hj : j < q)
    (hf : ∀ i < q, i ≠ j → PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    action (q+1) P g = 0 := by
  let F := FractionRing (R n)
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap ℝ F).injective
  let ι := algebraMap (R n) F
  obtain ⟨e,c,he,ha,hc⟩ := h.full
  have hv := h.prefix (Nat.le_succ q)
  have hno := nonlinear_algebraic_pair_required F hn hv he ha hc hj hf
  by_contra hne
  obtain ⟨i,_,hl,_,hm,_⟩ := interior_root F hn (by omega) h hi hne he ha
  exact hno (path_mono ℝ ι c (show i+1 ≤ q from hl) hm)

variable {k : ℕ}

theorem no_two_algebraic_cycle (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hp : P.p (q+1) = P.p 0) (hu : P.u (q+1) = P.u 0)
    (ht : ∀ i < q+1, 0 < constantCoeff (P.travel i))
    (hj : j < k) (hk : k < q+1)
    (hm : ∀ i < q+1, i ≠ j → i ≠ k → PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    False := by
  let A := P.roll (q+1) (j+1)
  have hj' : j+1 < q+1 := by omega
  have hv : Valid (q+1) A := h.roll hj' hp hu
  obtain ⟨hp',hu'⟩ := roll_closes P hj'
  have hi : IdentityOnLines (q+1) A (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using hu',0,by simpa using hp'.symm⟩
  have hx : 0 < constantCoeff (action (q+1) A (identityMotion n)) :=
    cyclic_positive hv (Nat.succ_pos q) hu' hp' (fun i hle => ht _ (cycleIndex_lt hj' hle.le))
  have ha : action (q+1) A (identityMotion n) = 0 := by
    apply formal_single_algebraic_prefix hn hv hi (by omega : k-(j+1) < q)
    intro i hi' he
    simp only [A,Path.roll,Function.comp_apply,cycleIndex_next hp]
    apply hm _ (cycleIndex_lt hj' (by omega : i ≤ q+1))
    · unfold cycleIndex
      split <;> omega
    · unfold cycleIndex
      split <;> omega
  rw [ha,map_zero] at hx
  exact (lt_irrefl _) hx

end Ivrii.Formal
