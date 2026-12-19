module
public import TwoTermWeylLawLean.R9Ivrii.ComplexLine
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! ## The kernel inclusion sufficient for closing a word, §18.2

The input refers to *all* base-field elements which become squares, without
naming the orientation class or assuming any property of the action.
We need only inclusion in the span, and only a field supporting the
tangent data. Specialization to the full marked field is explicit below.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {g : Motion n} {L : Type} [Field L] [Algebra ℝ L]

def KernelBound (c : Vars n → L) (F H : Subfield L) : Prop :=
  F ≤ H ∧ ∀ y ∈ H, y ^ 2 ∈ F → ∃ Qs : List (Quadric n), ∃ z ∈ F,
    z ^ 2 = y ^ 2 * aeval c (discProd Qs)

variable {K : Type} [Field K] [Algebra K L]

omit [Algebra ℝ L] in
theorem line_direction_mem (K : Type) [Field K] [Algebra K L] (c : Vars n → L) :
    (1 + ∑ i : Fin n, c (.inl i) ^ 2) ∈ IntermediateField.adjoin K (Set.range c) := by
  let F := (IntermediateField.adjoin K (Set.range c)).toSubfield
  exact F.add_mem F.one_mem (F.sum_mem fun i _ => F.pow_mem
    (IntermediateField.subset_adjoin K _ (Set.mem_range_self (Sum.inl i))) _)

theorem zero_of_kernel (h : Valid q P) (hi : IdentityOnLines q P g)
    {ι : R n →+* L} (inj : Function.Injective ι) {e : Axes n} {c : Vars n → R n}
    (hb : MvPowerSeries.constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none))
    {H : Subfield L} (hm : Supports ι H P q)
    (hk : KernelBound (ι ∘ c) (lineField K ι c).toSubfield H)
    (hd : ∀ z ∈ lineField K ι c, ∀ Qs : List (Quadric n),
      z ^ 2 ≠ (1 + ∑ i : Fin n, ι (c (.inl i)) ^ 2) * aeval (ι ∘ c) (discProd Qs)) :
    action q P g = 0 := by
  have hs : Scaled ι H (scale ι (P.u 0) e) (P.u 0) :=
    fun j => hk.1 (scale_rational_direction (K := K) inj hb ha j)
  by_contra hne
  have hy := support_recovery inj h hm hs hi hne
  have he := scale_square inj hb ha (h.unit 0 (Nat.zero_le _))
  obtain ⟨Qs,z,hz,hz'⟩ := hk.2 _ hy (by rw [he]; exact line_direction_mem K (ι ∘ c))
  rw [he] at hz'
  exact hd z hz Qs hz'

theorem formal_real_kernel (hn : 1 ≤ n) (h : Valid q P) (hi : IdentityOnLines q P g)
    (φ : R n →ₐ[ℝ] L) (inj : Function.Injective φ) {e : Axes n} {c : Vars n → R n}
    (hb : MvPowerSeries.constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none))
    (hc : AlgebraicIndependent ℝ c) {H : Subfield L} (hm : Supports φ.toRingHom H P q)
    (hk : KernelBound (φ ∘ c) (lineField ℝ φ.toRingHom c).toSubfield H) :
    action q P g = 0 :=
  zero_of_kernel h hi (ι := φ.toRingHom) inj hb ha hm hk
    (fun _ hz => real_orientation_not_spanned hn (hc.map' inj) hz)

variable [Algebra ℂ L] [IsScalarTower ℝ ℂ L]

theorem formal_complex_kernel (hn : 1 ≤ n) (h : Valid q P) (hi : IdentityOnLines q P g)
    (φ : R n →ₐ[ℝ] L) (inj : Function.Injective φ) {e : Axes n} {c : Vars n → R n}
    (hb : MvPowerSeries.constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none))
    (hc : AlgebraicIndependent ℝ c) {H : Subfield L} (hm : Supports φ.toRingHom H P q)
    (hk : KernelBound (φ ∘ c) (lineField ℂ φ.toRingHom c).toSubfield H) :
    action q P g = 0 :=
  zero_of_kernel h hi (ι := φ.toRingHom) inj hb ha hm hk
    (fun _ hz => complex_orientation_not_spanned hn ((hc.map' inj).extendScalars ℂ) hz)

/-- Application to the field of marks, assuming the kernel inclusion for
the actual line chart. This is the last implication in the closing argument.
The reduced-path theorem in §18.1 is a separate mathematical input. -/
theorem formal_marked_kernel (hn : 1 ≤ n) (h : Valid q P) (hi : IdentityOnLines q P g)
    (φ : R n →ₐ[ℝ] L) (inj : Function.Injective φ)
    (hk : ∀ e : Axes n, ∀ c : Vars n → R n, MvPowerSeries.constantCoeff (P.u 0 (e none)) ≠ 0 →
      (∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
        P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none)) →
      AlgebraicIndependent ℝ c → KernelBound (φ ∘ c) (lineField ℂ φ.toRingHom c).toSubfield
        (pathField ℂ φ.toRingHom c q P).toSubfield) :
    action q P g = 0 := by
  obtain ⟨e,c,hb,ha,hc⟩ := h.full.independent
  apply formal_complex_kernel hn h hi φ inj hb (fun i => (ha i).1) hc _ (hk e c hb ha hc)
  apply ContainsMarks.supports
  apply path_contains
  intro r
  refine ⟨algebraMap ℝ ℂ r, ?_⟩
  rw [← IsScalarTower.algebraMap_apply ℝ ℂ L, MvPowerSeries.c_eq_algebraMap]
  exact φ.commutes r

end Ivrii.Formal
