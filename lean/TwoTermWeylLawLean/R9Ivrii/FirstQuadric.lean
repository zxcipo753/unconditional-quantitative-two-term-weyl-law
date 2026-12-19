module
public import TwoTermWeylLawLean.R9Ivrii.QuadricMark
import Mathlib.Tactic.Ring

/-! ## The first quadric mark lies in a discriminant extension

The initial anchor need not belong to the input field. The intercept
relations eliminate it before we solve for the height of the mark.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {e : Axes n} {Q : Quadric n}
variable {L : Type} [Field L] [Algebra ℝ L]

theorem Quadric.eval_line (Q : Quadric n) (c : Vars n → L) (t : L) :
    Q.value ((aeval c ∘ Q.base) + t • (aeval c ∘ slopeVec n)) =
      aeval c Q.lead * t ^ 2 + aeval c Q.middle * t + aeval c Q.const := by
  rw [Q.expand, Q.gradient_dot]
  simp only [value, form, lin, Function.comp_apply, lead, middle, const, bilin, linear,
    map_add, map_sum, map_mul, aeval_C]

theorem Quadric.first_line (Q : Quadric n) (φ : R n →ₐ[ℝ] L)
    (hv : Valid q P) (hq : 0 < q) {c : Vars n → R n}
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none)) :
    φ ∘ Q.rel e (P.p 1) = (aeval (φ ∘ c) ∘ Q.base) +
      φ (Q.rel e (P.p 1) none) • (aeval (φ ∘ c) ∘ slopeVec n) := by
  have h1 := hv.line 0 hq
  funext j
  cases j with
  | none => simp [slopeVec, base]
  | some i =>
    simp only [Function.comp_apply, rel, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      (ha i).1, (ha i).2, slopeVec, base, map_add, map_sub, map_mul, aeval_X, aeval_C,
      AlgHom.commutes]
    ring

theorem Quadric.first_mem [CharZero L] (hn : 1 ≤ n) (h : Q.Word e P q) (hv : Valid q P)
    (hq : 0 < q) (φ : R n →ₐ[ℝ] L) (inj : Function.Injective φ)
    {c : Vars n → R n} (hc : AlgebraicIndependent ℝ c)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none)) :
    ∃ r : L, r ^ 2 = aeval (φ ∘ c) Q.disc ∧ ∀ j, φ (P.p 1 j) ∈
      insertRoot (lineField ℝ φ.toRingHom c).toSubfield r := by
  let F := (lineField ℝ φ.toRingHom c).toSubfield
  let u := φ ∘ c
  have hp (D : Pol n) : aeval u D ∈ F := linePoly_mem u D
  have hne := Q.disc_ne hn (hc.map' inj)
  rw [disc, map_sub, map_pow, map_mul, map_mul, map_ofNat] at hne
  have ht := ((h 0 hq).map φ inj).1
  change Q.value (φ ∘ Q.rel e (P.p 1)) = 0 at ht
  rw [Q.first_line φ hv hq ha, Q.eval_line] at ht
  obtain ⟨r,hr,hr'⟩ := root_from_disc (hp Q.lead) (hp Q.middle) (hp Q.const) ht hne
  refine ⟨r,by rw [disc, map_sub, map_pow, map_mul, map_mul, map_ofNat]; exact hr,?_⟩
  have hle := le_insertRoot F r
  have hreal (a : ℝ) : algebraMap ℝ L a ∈ insertRoot F r :=
    hle ((lineField ℝ φ.toRingHom c).algebraMap_mem a)
  apply (Q.rel_mem_iff e φ hreal _).mp
  rw [Q.first_line φ hv hq ha]
  intro j
  exact (insertRoot F r).add_mem (hle (hp _)) ((insertRoot F r).mul_mem hr' (hle (hp _)))

end Ivrii.Formal
