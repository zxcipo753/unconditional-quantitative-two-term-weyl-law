module
public import TwoTermWeylLawLean.R9Ivrii.ContactCurvature

/-! # Varying one slope and intercept at a nonlinear contact -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc

variable {n : ℕ} {L : Type} [Field L] [Algebra ℂ L]

/-- The parameter on the tangent curve is the height of the point of tangency. -/
structure TangentSlice (c : Vars n → L) (y : L) (i : Fin n) where
  G : Derivation ℤ L L
  T : L
  constants : ∀ r, G (algebraMap ℂ L r) = 0
  slopes : ∀ j, G (c (.inl j)) = 0
  offsets : ∀ j, j ≠ i → G (c (.inr j)) = 0
  height : G y = 1
  speed : G T ≠ 0
  tangent : T = c (.inl i) + G (c (.inr i))

variable {P : Path n} {e : Axes n} {b : Vars n → R n}
local notation "ι" => algebraMap (R n) (PhaseFrac n)
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

omit [Algebra ℂ L] in
theorem inv_moving {x : L} (D : Derivation ℤ L L) (hx : x ≠ 0) (hd : D x ≠ 0) :
    D x⁻¹ ≠ 0 := by
  rw [Derivation.leibniz_inv,smul_eq_mul]
  exact mul_ne_zero (by simp [hx]) hd

theorem Valid.tangent_slice (h : Valid 1 P) (hs : Start P e b)
    (ho : phaseEmb n (P.p 1 (e none)) ∉ (lineField ℂ φ b).toSubfield) :
    ∃ i, Nonempty (TangentSlice (phaseEmb n ∘ b) (phaseEmb n (P.p 1 (e none))) i) := by
  let y := ι (P.p 1 (e none))
  let E := (lineField ℝ ι b).toSubfield
  have hy : y ∉ E := by
    rw [lineField_complex_eq] at ho
    exact fun hh => ho (imaginaryBase_mem _ _ hh)
  obtain ⟨W,D,hw,hd,hc,hf⟩ := line_derivations (PhaseFrac n) hs.jac
  have H : LineSystem D (ι ∘ b) E := by
    refine ⟨frame_commute hw hd hc,hc,
      fun j => IntermediateField.subset_adjoin _ _ (Set.mem_range_self j),hf,?_⟩
    intro z hz
    obtain ⟨r,rfl⟩ := frame_constants hw hd hz
    rw [phase_constants]
    exact (lineField ℝ ι b).algebraMap_mem r
  obtain ⟨hp,_⟩ := pencilOp_fixes (IsFractionRing.injective (R n) (PhaseFrac n))
    (h.incidence 0 Nat.one_pos) (h.transverse 0 Nat.one_pos) hs.first
    (incident_shift_coordinates h hs.chart) hd hc
  obtain ⟨i,hi,hi'⟩ := H.curved hy (hp _)
  let B := D (.inr i)
  let d := (B y)⁻¹ • B
  have hd' (t) : d t = (B y)⁻¹ * B t := rfl
  obtain ⟨G,hG⟩ := extend_derivation (PhaseAlg n) d
  have hg (j) : G ((phaseEmb n ∘ b) j) =
      fracToAlg n ((B y)⁻¹ * (Pi.single (.inr i) 1 : Vars n → PhaseFrac n) j) := by
    change G (algebraMap (PhaseFrac n) (PhaseAlg n) (ι (b j))) = _
    rw [hG,hd',hc]
    rfl
  have hg0 (r) : G (algebraMap ℝ (PhaseAlg n) r) = 0 := by
    rw [IsScalarTower.algebraMap_apply ℝ (PhaseFrac n) (PhaseAlg n),hG,hd',
      ← phase_constants n (PhaseFrac n),show B = D (.inr i) from rfl,hd _ (MvPowerSeries.C r),vary_const,
      map_zero,mul_zero,map_zero]
  have hgi (r) : G (algebraMap ℂ (PhaseAlg n) r) = 0 :=
    algebraic_is_constant (K := ℝ)
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℝ ℂ (PhaseAlg n))
        (Algebra.IsAlgebraic.isAlgebraic r)) G hg0
  refine ⟨i,⟨G,(phaseEmb n ∘ b) (.inl i) + fracToAlg n (B y)⁻¹,hgi,
    fun j => by rw [hg]; simp,fun j hj => by rw [hg]; simp [hj],?_,?_,by rw [hg]; simp⟩⟩
  · change G (algebraMap (PhaseFrac n) (PhaseAlg n) y) = 1
    rw [hG,hd',inv_mul_cancel₀ hi,map_one]
  · rw [map_add,hg,Pi.single_eq_of_ne (by simp : (Sum.inl i : Vars n) ≠ .inr i),
      mul_zero,map_zero,zero_add]
    change G (algebraMap (PhaseFrac n) (PhaseAlg n) ((B y)⁻¹)) ≠ 0
    rw [hG,hd']
    exact (map_ne_zero _).mpr (mul_ne_zero (inv_ne_zero hi) (inv_moving B hi hi'))

namespace TangentSlice
variable {c : Vars n → L} {y : L} {i : Fin n} (w : TangentSlice c y i)

def line (c : Vars n → L) (i : Fin n) (a b : L) : Vars n → L :=
  Sum.elim (Function.update (c ∘ Sum.inl) i a) (Function.update (c ∘ Sum.inr) i b)

omit [Field L] [Algebra ℂ L] in
@[simp] theorem line_a (a b : L) : line c i a b (.inl i) = a := by simp [line]
omit [Field L] [Algebra ℂ L] in
@[simp] theorem line_b (a b : L) : line c i a b (.inr i) = b := by simp [line]

def U := c (.inr i) + (c (.inl i) - w.T) * y

def params := line c i w.T w.U

theorem offset_rate : w.G w.U = - y * w.G w.T := by
  rw [U,map_add,Derivation.leibniz,map_sub,w.slopes,w.height,smul_eq_mul,smul_eq_mul]
  linear_combination -w.tangent

theorem replace_free {j : Vars n} {x : L} (hc : AlgebraicIndependent ℂ c)
    (G : Derivation ℤ L L) (hr : ∀ r, G (algebraMap ℂ L r) = 0)
    (hfix : ∀ k, k ≠ j → G (c k) = 0) (hx : G x ≠ 0) :
    AlgebraicIndependent ℂ (Function.update c j x) := by
  let s := {k | k ≠ j}
  let d := Function.update c j x
  have h : AlgebraicIndepOn ℂ d s := by
    have he : (fun k : s => d k) = fun k : s => c k := funext fun k =>
      Function.update_of_ne k.2 _ _
    unfold AlgebraicIndepOn
    rw [he]
    exact hc.comp Subtype.val Subtype.val_injective
  rw [← AlgebraicIndepOn.univ, show (Set.univ : Set (Vars n)) = insert j s by
    ext k; simp [s,Classical.em]]
  apply h.insert
  rw [show d j = x from Function.update_self _ _ _]
  intro ha
  have H : (IntermediateField.adjoin ℂ (d '' s)).toSubfield ≤
      stationary (fun _ : Unit => G) := by
    intro z hz
    change z ∈ IntermediateField.adjoin ℂ (d '' s) at hz
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨k,hk,rfl⟩ := hz
      rw [show d k = c k from Function.update_of_ne hk _ _]
      exact fun _ => hfix k hk
    | algebraMap z => exact fun _ => hr z
    | add _ _ _ _ hz ht => exact Subfield.add_mem _ hz ht
    | mul _ _ _ _ hz ht => exact Subfield.mul_mem _ hz ht
    | inv _ _ hz => exact Subfield.inv_mem _ hz
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  exact hx (algebraic_is_constant (algebraic_adjoin_iff.mp ha) G fun t => H t.2 ())

end TangentSlice
end Ivrii.Formal
