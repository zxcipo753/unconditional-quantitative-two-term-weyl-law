module
public import TwoTermWeylLawLean.R9Ivrii.MovedValue
import Mathlib.Tactic.Ring

/-! ## Quadratic intersections on either end of the initial ray -/

public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal

variable {n : ℕ} {p : V n} {a e : Axes n} {Q : Quadric n} {g : Motion n}
variable {L : Type} [Field L] [Algebra ℝ L]

theorem Quadric.point_mem [CharZero L] (hn : 1 ≤ n) (hz : Q.value (Q.rel a p) = 0)
    (φ : R n →ₐ[ℝ] L) (inj : Function.Injective φ)
    {c : Vars n → R n} (hc : AlgebraicIndependent ℝ c)
    (ha : ∀ i, p (a (some i)) = c (.inr i) + c (.inl i) * p (a none)) :
    ∃ r : L, r ^ 2 = aeval (φ ∘ c) Q.disc ∧ CoordsIn φ.toRingHom
      (insertRoot (lineField ℝ φ.toRingHom c).toSubfield r) p := by
  have he : φ ∘ Q.rel a p = (aeval (φ ∘ c) ∘ Q.base) +
      φ (Q.rel a p none) • (aeval (φ ∘ c) ∘ slopeVec n) := by
    funext j
    cases j with
    | none => simp [slopeVec,base]
    | some i =>
      simp only [Function.comp_apply,rel,ha i,slopeVec,base,map_add,map_sub,map_mul,
        aeval_X,aeval_C,AlgHom.commutes,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
  let F := (lineField ℝ φ.toRingHom c).toSubfield
  let u := φ ∘ c
  have hp (D : Pol n) : aeval u D ∈ F := linePoly_mem u D
  have hne := Q.disc_ne hn (hc.map' inj)
  rw [disc, map_sub, map_pow, map_mul, map_mul, map_ofNat] at hne
  have ht : Q.value (φ ∘ Q.rel a p) = 0 := by
    simpa only [value,form,lin,Function.comp_apply,map_add,map_sum,map_mul,AlgHom.commutes,
      map_zero] using congrArg φ hz
  rw [he,Q.eval_line] at ht
  obtain ⟨r,hr,hr'⟩ := root_from_disc (hp Q.lead) (hp Q.middle) (hp Q.const) ht hne
  refine ⟨r,by rw [disc,map_sub,map_pow,map_mul,map_mul,map_ofNat]; exact hr,?_⟩
  have hle := le_insertRoot F r
  have hreal (x : ℝ) : algebraMap ℝ L x ∈ insertRoot F r :=
    hle ((lineField ℝ φ.toRingHom c).algebraMap_mem x)
  apply (Q.rel_mem_iff a φ hreal _).mp
  rw [he]
  intro j
  exact (insertRoot F r).add_mem (hle (hp _)) ((insertRoot F r).mul_mem hr' (hle (hp _)))

theorem Quadric.moved_mem [CharZero L] (hn : 1 ≤ n) (hz : Q.value (Q.rel e p) = 0)
    (φ : R n →ₐ[ℝ] L) (inj : Function.Injective φ)
    {c : Vars n → R n} (hc : AlgebraicIndependent ℝ c)
    (ha : ∀ i, (g.rotate p + g.shift) (a (some i)) =
      c (.inr i) + c (.inl i) * (g.rotate p + g.shift) (a none)) :
    ∃ r : L, r ^ 2 = aeval (φ ∘ c) (Q.moved g e a).disc ∧ CoordsIn φ.toRingHom
      (insertRoot (lineField ℝ φ.toRingHom c).toSubfield r) p := by
  obtain ⟨r,hr,hm⟩ := Quadric.point_mem hn ((Q.moved_value g e a p).trans hz) φ inj hc ha
  refine ⟨r,hr,?_⟩
  have hreal (x : ℝ) : φ.toRingHom (MvPowerSeries.C x) ∈
      insertRoot (lineField ℝ φ.toRingHom c).toSubfield r := by
    apply le_insertRoot
    change φ (MvPowerSeries.C x) ∈ lineField ℝ φ.toRingHom c
    rw [MvPowerSeries.c_eq_algebraMap,φ.commutes]
    exact (lineField ℝ φ.toRingHom c).algebraMap_mem _
  apply coords_unrotate (g := g) hreal
  have hh := hm.sub (v := g.shift) (fun j => hreal (g.t j))
  rwa [add_sub_cancel_right] at hh

end Ivrii.Formal
