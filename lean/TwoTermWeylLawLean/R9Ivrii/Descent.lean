module
public import TwoTermWeylLawLean.R9Ivrii.TangentField

/-! ## Square roots in purely transcendental fields

This descent does not use an algebraic closure of the constants, and
the transcendence basis need not be finite. It treats rational extensions.
It does not assert that general free incidences are rational extensions.
-/

@[expose] public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {K L : Type} [Field K] [Field L]

theorem fraction_square_descends {σ : Type} {a : K}
    (y : FractionRing (MvPolynomial σ K))
    (he : y ^ 2 = algebraMap _ _ (MvPolynomial.C a : MvPolynomial σ K)) :
    ∃ b : K, b ^ 2 = a := by
  have hi : IsIntegral (MvPolynomial σ K) (y ^ 2) := by
    rw [he]
    exact isIntegral_algebraMap
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := MvPolynomial σ K) (by decide : 0 < 2) hi
  have h : p ^ 2 = MvPolynomial.C a := by
    apply IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
    rw [map_pow, hp, he]
  exact ⟨MvPolynomial.eval 0 p, by rw [← map_pow, h, MvPolynomial.eval_C]⟩

theorem adjoin_square_descends [Algebra K L] {σ : Type} {v : σ → L}
    (hv : AlgebraicIndependent K v) {y : L}
    (hy : y ∈ IntermediateField.adjoin K (range v)) {a : K}
    (he : y ^ 2 = algebraMap K L a) : ∃ b : K, b ^ 2 = a := by
  let z := hv.aevalEquivField.symm ⟨y,hy⟩
  apply fraction_square_descends z
  apply hv.aevalEquivField.injective
  rw [map_pow, show hv.aevalEquivField z = ⟨y,hy⟩ from hv.aevalEquivField.apply_symm_apply _]
  apply Subtype.ext
  rw [hv.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_C]
  exact he

/-- Every square root available upstairs that is quadratic over the
lower field was already present downstairs. -/
def PreservesSquares (F H : Subfield L) : Prop :=
  F ≤ H ∧ ∀ y ∈ H, y ^ 2 ∈ F → y ∈ F

theorem PreservesSquares.refl (F : Subfield L) : PreservesSquares F F :=
  ⟨le_rfl, fun _ h _ => h⟩

theorem PreservesSquares.trans {F G H : Subfield L} (h : PreservesSquares F G)
    (k : PreservesSquares G H) : PreservesSquares F H :=
  ⟨h.1.trans k.1, fun y hy h2 => h.2 y (k.2 y hy (h.1 h2)) h2⟩

theorem rational_preserves (F : Subfield L) {σ : Type} {v : σ → L}
    (hv : AlgebraicIndependent F v) :
    PreservesSquares F (IntermediateField.adjoin F (range v)).toSubfield := by
  constructor
  · intro x hx
    exact (IntermediateField.adjoin F (range v)).algebraMap_mem ⟨x,hx⟩
  · intro y hy h2
    obtain ⟨b,hb⟩ := adjoin_square_descends hv hy (a := ⟨y^2,h2⟩) rfl
    have he : y ^ 2 = (b : L) ^ 2 := congrArg Subtype.val hb.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with ha | ha
    · rw [ha]; exact b.2
    · rw [ha]; exact F.neg_mem b.2

theorem tower_preserves (F : ℕ → Subfield L) {q : ℕ}
    (hs : ∀ j < q, PreservesSquares (F j) (F (j+1))) :
    PreservesSquares (F 0) (F q) := by
  induction q with
  | zero => exact PreservesSquares.refl _
  | succ j ih =>
    exact (ih fun i hi => hs i (Nat.lt_succ_of_lt hi)).trans (hs j (Nat.lt_succ_self _))

variable {n q : ℕ} {P : Path n} {g : Motion n}
variable {ι : R n →+* L} {c : Vars n → R n} {e : Axes n}

/-- Special case of the final obstruction when the entire tower
preserves square classes. Quadrics need more delicate kernel control. -/
theorem zero_of_tower [CharZero K] [Algebra K L] (hn : 1 ≤ n) (h : Valid q P)
    (hi : IdentityOnLines q P g) (inj : Function.Injective ι)
    (hb : MvPowerSeries.constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none))
    (hc : AlgebraicIndependent K (ι ∘ c)) {H : Subfield L}
    (hH : PreservesSquares (lineField K ι c).toSubfield H) (hm : Supports ι H P q) :
    action q P g = 0 := by
  let F := (lineField K ι c).toSubfield
  have hr := scale_rational_direction (K := K) inj hb ha
  have hs : Scaled ι H (scale ι (P.u 0) e) (P.u 0) := fun j => hH.1 (hr j)
  by_contra hne
  have hmem := support_recovery inj h hm hs hi hne
  have he := scale_square inj hb ha (h.unit 0 (Nat.zero_le _))
  have hx : scale ι (P.u 0) e ^ 2 ∈ F := by
    rw [← normClassRep_eq (ι := ι) (h.unit 0 (Nat.zero_le _)), normClassRep]
    exact F.sum_mem fun j _ => F.pow_mem (hr j) _
  exact line_nonsquare hn hc (hH.2 _ hmem hx) he

theorem formal_rational (hn : 1 ≤ n) (h : Valid q P) (hi : IdentityOnLines q P g)
    [Algebra ℝ L] (φ : R n →ₐ[ℝ] L) (inj : Function.Injective φ)
    {c : Vars n → R n} {e : Axes n} (hb : MvPowerSeries.constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none))
    (hc : AlgebraicIndependent ℝ c) {σ : Type} {v : σ → L}
    (hv : AlgebraicIndependent (lineField ℝ φ.toRingHom c).toSubfield v)
    (hm : Supports φ.toRingHom
      (IntermediateField.adjoin (lineField ℝ φ.toRingHom c).toSubfield (range v)).toSubfield P q) :
    action q P g = 0 :=
  zero_of_tower hn h hi (ι := φ.toRingHom) inj hb ha (hc.map' inj)
    (rational_preserves _ hv) hm

end Ivrii.Formal
