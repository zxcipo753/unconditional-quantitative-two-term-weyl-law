module
public import TwoTermWeylLawLean.R9Ivrii.InfiniteTable

/-! ## Removing plane and infinite-rank ends from a marked orientation test -/

@[expose] public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q r : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

def PlaneOrInfinite (G : Graph n) (p : V n) : Prop :=
  InfiniteJets G p ∨ (∀ j, ∃ x : ℝ, G.normal p j = C x)

theorem strip_ends (h : Valid q P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hr : r ≤ q)
    (hf : ∀ i, r ≤ i → i < q → PlaneOrInfinite (P.graph i) (P.p (i+1))) :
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
    · exact infinite_step_closed L h he ha hc ht x hx
        (algebraic_mono (fun _ hz => path_mono ℝ ι c hq hz) hy)
    · exact (plane_step_eq L h he ha hc ht).le hx

theorem strip_orientation (h : Valid q P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hr : r ≤ q)
    (hf : ∀ i, r ≤ i → i < q → PlaneOrInfinite (P.graph i) (P.p (i+1))) :
    let ι := algebraMap (R n) L
    scale ι (P.u 0) e ∈ pathField ℝ ι c q P →
    scale ι (P.u 0) e ∈ pathField ℝ ι c r P := by
  intro ι hx
  let F := (pathField ℝ ι c r P).toSubfield
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have hs : Scaled ι F (scale ι (P.u 0) e) (P.u 0) := fun j =>
    line_le_path (scale_rational_direction (K := ℝ) inj he (fun i => (ha i).1) j)
  apply strip_ends L h he ha hc hr hf _ hx
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  exact isAlgebraic_algebraMap (A := L) (⟨_,hs.square (h.unit 0 (Nat.zero_le q))⟩ : F)

end Ivrii.Formal
