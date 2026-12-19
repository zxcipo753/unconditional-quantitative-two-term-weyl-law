module
public import TwoTermWeylLawLean.R9Ivrii.ReverseFields

/-! ## A two-mark orientation root requires two algebraic positions -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem second_root (hn : 1 ≤ n) (h : Valid 2 P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0) :
    let ι := algebraMap (R n) L
    scale ι (P.u 0) e ∈ pathField ℝ ι c 2 P →
      P.travel 1 ≠ 0 ∧ ¬AlgebraicIndependent ℝ (P.p 2) := by
  intro ι hx
  let x := scale ι (P.u 0) e
  let F := (pathField ℝ ι c 1 P).toSubfield
  have h0 : x ∉ F := single_mark_nonsquare L hn (h.prefix (by decide)) he ha
  obtain ⟨a,hb⟩ := choose_formal_axes (h.unit 1 (by decide))
  have hk : P.u 1 (a none) ≠ 0 := fun he' => hb (by rw [he',map_zero])
  have ht : P.travel 1 ≠ 0 := by
    intro hz
    have m : ContainsMarks ι F 1 P :=
      path_contains (K := ℝ) (fun r => ⟨r,phase_constants n L r⟩)
    have hp : P.p 2 = P.p 1 := by rw [h.line 1 (by decide),hz,zero_smul,add_zero]
    have hy : ι (P.p 2 (a none)) ∈ F := hp ▸ m.position 0 Nat.one_pos (a none)
    have hy' : IsAlgebraic F (ι (P.p 2 (a none))) :=
      isAlgebraic_algebraMap (A := L) (⟨_,hy⟩ : F)
    have heq := (algebraic_step (q := 1) L h he ha hc hk hy').1
    change (pathField ℝ ι c 2 P).toSubfield = insertRoot F (ι (P.p 2 (a none))) at heq
    change x ∈ (pathField ℝ ι c 2 P).toSubfield at hx
    rw [heq] at hx
    exact h0 (insertRoot_le le_rfl hy hx)
  refine ⟨ht,fun hp => h0 ?_⟩
  have ht' := transcendental_second L h he ha hc ht hp hk
  apply transcendental_step (q := 1) L h he ha hc ht' x hx
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have hs : Scaled ι F x (P.u 0) :=
    fun j => line_le_path (scale_rational_direction (K := ℝ) inj he (fun i => (ha i).1) j)
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  exact isAlgebraic_algebraMap (A := L) (⟨_,hs.square (h.unit 0 (by decide))⟩ : F)

theorem pair_root (hn : 1 ≤ n) (h : Valid 2 P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0) :
    let ι := algebraMap (R n) L
    scale ι (P.u 0) e ∈ pathField ℝ ι c 2 P → P.travel 1 ≠ 0 ∧
      ¬AlgebraicIndependent ℝ (P.p 1) ∧ ¬AlgebraicIndependent ℝ (P.p 2) := by
  intro ι hx
  obtain ⟨b,d,hb,hd,hj⟩ := h.full_at 2 le_rfl
  have hr := (reversed_field L h he ha hb hd).2.mp hx
  obtain ⟨ht,h2⟩ := second_root L hn h he ha hc hx
  exact ⟨ht,(second_root L hn h.back hb hd hj hr).2,h2⟩

end Ivrii.Formal
