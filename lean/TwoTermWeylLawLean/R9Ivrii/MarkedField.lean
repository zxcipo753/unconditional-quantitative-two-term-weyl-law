module
public import TwoTermWeylLawLean.R9Ivrii.LineField
public import TwoTermWeylLawLean.R9Ivrii.Orientation

/-! ## The path field and the quadratic obstruction, §§1.3 and 18.2

K is the constant field, L an ambient field containing the formal series.
The generators are the initial line coordinates and the actual individual
data at marked contacts. No derivatives in the common phase variables
are among the generators. -/

@[expose] public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal
variable {n q : ℕ} {P : Path n} {g : Motion n}
variable {K L : Type} [Field K] [Field L] [Algebra K L]

def marks (P : Path n) (q : ℕ) : Set (R n) :=
  {x | ∃ i < q, (∃ j, P.p (i+1) j = x) ∨
    ∃ is, (P.graph i).jet (P.p (i+1)) is = x}

def lineField (K : Type) [Field K] [Algebra K L] (ι : R n →+* L) (c : Vars n → R n) :=
  IntermediateField.adjoin K (range (ι ∘ c))

def pathField (K : Type) [Field K] [Algebra K L] (ι : R n →+* L) (c : Vars n → R n)
    (q : ℕ) (P : Path n) :=
  IntermediateField.adjoin K (range (ι ∘ c) ∪ ι '' marks P q)

variable {ι : R n →+* L} {c : Vars n → R n} {e : Axes n}

theorem line_le_path : lineField K ι c ≤ pathField K ι c q P :=
  IntermediateField.adjoin.mono K _ _ subset_union_left

theorem path_contains (hconst : ∀ r : ℝ, ∃ s : K, ι (C r) = algebraMap K L s) :
    ContainsMarks ι (pathField K ι c q P).toSubfield q P where
  constants r := by
    obtain ⟨s, hs⟩ := hconst r
    rw [hs]
    exact (pathField K ι c q P).algebraMap_mem s
  position i hi j := IntermediateField.subset_adjoin K _ <|
    Or.inr ⟨_, ⟨i, hi, Or.inl ⟨j,rfl⟩⟩, rfl⟩
  jets i hi is := IntermediateField.subset_adjoin K _ <|
    Or.inr ⟨_, ⟨i, hi, Or.inr ⟨is,rfl⟩⟩, rfl⟩

def scale (ι : R n →+* L) (u : V n) (e : Axes n) := (ι (u (e none)))⁻¹

theorem scale_components {u : V n} (inj : Function.Injective ι)
    (hb : constantCoeff (u (e none)) ≠ 0)
    (ha : ∀ i, u (e (some i)) = c (.inl i) * u (e none)) :
    scale ι u e * ι (u (e none)) = 1 ∧
    ∀ i, scale ι u e * ι (u (e (some i))) = ι (c (.inl i)) := by
  have hz : ι (u (e none)) ≠ 0 := by
    intro he
    exact hb (by rw [inj (he.trans (map_zero _).symm), map_zero])
  refine ⟨inv_mul_cancel₀ hz, fun i => ?_⟩
  rw [ha, map_mul, scale, mul_left_comm, inv_mul_cancel₀ hz, mul_one]

theorem scale_rational_direction {u : V n} (inj : Function.Injective ι)
    (hb : constantCoeff (u (e none)) ≠ 0)
    (ha : ∀ i, u (e (some i)) = c (.inl i) * u (e none)) :
    Scaled ι (lineField K ι c).toSubfield (scale ι u e) u := by
  obtain ⟨hz, ht⟩ := scale_components inj hb ha
  intro j
  obtain ⟨a,rfl⟩ := e.surjective j
  cases a with
  | none => rw [hz]; exact (lineField K ι c).one_mem
  | some i =>
    rw [ht]
    exact IntermediateField.subset_adjoin K _ ⟨.inl i, rfl⟩

theorem scale_square {u : V n} (inj : Function.Injective ι)
    (hb : constantCoeff (u (e none)) ≠ 0)
    (ha : ∀ i, u (e (some i)) = c (.inl i) * u (e none)) (hu : u ⬝ᵥ u = 1) :
    scale ι u e ^ 2 = 1 + ∑ i : Fin n, ι (c (.inl i)) ^ 2 := by
  obtain ⟨hz, ht⟩ := scale_components inj hb ha
  rw [← normClassRep_eq (ι := ι) hu, normClassRep, ← Equiv.sum_comp e, Fintype.sum_option]
  simp only [hz, ht, one_pow]

/-- A nonzero constant action forces a genuinely new quadratic element
in the marked field. No regularity of the field extension is assumed. -/
theorem new_square_root [CharZero K] (hn : 1 ≤ n) (h : Valid q P)
    (hi : IdentityOnLines q P g) (hne : action q P g ≠ 0)
    (inj : Function.Injective ι)
    (hconst : ∀ r : ℝ, ∃ s : K, ι (C r) = algebraMap K L s)
    (hb : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none))
    (hc : AlgebraicIndependent K (ι ∘ c)) :
    ∃ y ∈ pathField K ι c q P, y ∉ lineField K ι c ∧
      y ^ 2 = 1 + ∑ i : Fin n, ι (c (.inl i)) ^ 2 ∧
      IsAlgebraic (lineField K ι c) y := by
  have hs : Scaled ι (pathField K ι c q P).toSubfield (scale ι (P.u 0) e) (P.u 0) :=
    fun j => line_le_path (scale_rational_direction (K := K) inj hb ha j)
  have hr := recover_scale inj h (path_contains hconst) hs hi hne
  have he := scale_square inj hb ha (h.unit 0 (Nat.zero_le _))
  refine ⟨_, hr, fun hm => line_nonsquare hn hc hm he, he, ?_⟩
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  have ht : scale ι (P.u 0) e ^ 2 ∈ lineField K ι c := by
    rw [he]
    refine (lineField K ι c).add_mem (lineField K ι c).one_mem
      ((lineField K ι c).sum_mem fun i _ => ?_)
    have hm : ι (c (.inl i)) ∈ lineField K ι c := IntermediateField.subset_adjoin K _ ⟨.inl i, rfl⟩
    rw [sq]
    exact (lineField K ι c).mul_mem hm hm
  exact isAlgebraic_algebraMap (A := L) (⟨_, ht⟩ : lineField K ι c)

/-- This is the field-theoretic obstruction with all line data extracted
from the specification. It applies, in particular, to an algebraic
extension of the real constants such as ℂ. -/
theorem obstruction [CharZero K] [Algebra ℝ K] [Algebra ℝ L] [IsScalarTower ℝ K L]
    [Algebra.IsAlgebraic ℝ K] (hn : 1 ≤ n) (h : Valid q P)
    (hi : IdentityOnLines q P g) (hne : action q P g ≠ 0)
    (φ : R n →ₐ[ℝ] L) (inj : Function.Injective φ) :
    ∃ e : Axes n, ∃ c : Vars n → R n,
      constantCoeff (P.u 0 (e none)) ≠ 0 ∧
      (∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
        P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none)) ∧
      AlgebraicIndependent K (φ ∘ c) ∧
      ∃ y ∈ pathField K φ.toRingHom c q P, y ∉ lineField K φ.toRingHom c ∧
        y ^ 2 = 1 + ∑ i : Fin n, φ (c (.inl i)) ^ 2 ∧
        IsAlgebraic (lineField K φ.toRingHom c) y := by
  obtain ⟨e, c, hb, he, hc⟩ := h.full.independent
  have hc' := (hc.map' (f := φ) inj).extendScalars K
  refine ⟨e, c, hb, he, hc', new_square_root hn h hi hne (ι := φ.toRingHom)
    inj ?_ hb (fun i => (he i).1) hc'⟩
  intro r
  refine ⟨algebraMap ℝ K r, ?_⟩
  rw [← IsScalarTower.algebraMap_apply ℝ K L, c_eq_algebraMap]
  exact φ.commutes r

end Ivrii.Formal
