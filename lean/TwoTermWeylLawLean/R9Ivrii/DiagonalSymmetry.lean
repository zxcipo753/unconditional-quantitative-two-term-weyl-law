module
public import TwoTermWeylLawLean.R9Ivrii.EndpointUnits

/-! ## All orders of agreement of a Darboux polynomial with its reflected copy -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal.SeriesChart.Fold

variable {K M : Type} [Field K] [CharZero K] [Field M] [CharZero M] {D : Derivation ℤ K K}
    {J : SeriesChart D M} {T : RayPlane M} {l r H G : M} {u c : K} {p q : M[X]}
    (w : J.Fold T l r u c)

include w

theorem improve (hp : J.Eigen T p H) (hq : J.Eigen T q G) (hh : J.Res H 0)
    (hl : J.Good (q.eval l)) (hs : ∀ i : ℕ, J.Good (q.eval (i : M)))
    {n : ℕ} (hn : n ≠ 0)
    (h : ∀ i : ℕ, J.Reg ((p.eval (i : M) - q.eval (i : M))/J.t^n)) (i : ℕ) :
    J.Reg ((p.eval (i : M) - q.eval (i : M))/J.t^(n+1)) := by
  have h0 : J.Reg ((p.eval l - q.eval l)/J.t^n) := by
    rw [← eval_sub]
    apply interpolate_reg w.left.reg
    intro k
    rw [eval_sub]
    exact h k
  obtain ⟨b,hb,hb'⟩ := hl
  have hv := w.rise.variation h0.choose_spec hb hb' (hp l w.left_fixed) (hq l w.left_fixed) hh
  have h1 : J.Res (((r-l)*H - (r-l)*G)/J.t^n) 0 := by
    rw [← mul_sub,mul_div_assoc]
    simpa only [zero_mul] using w.width.mul hv
  obtain ⟨a,ha,ha'⟩ := w.scalar i
  obtain ⟨d,hd,hd'⟩ := hs i
  obtain ⟨v,hv'⟩ := h i
  have h2 := ha.variation hv' hd hd' (hp.scalar l r i) (hq.scalar l r i)
    (by simpa only [zero_mul] using w.width.mul hh)
  have he : v = 0 := by
    by_contra hv0
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn) ha') hv0) hd'
      (h2.unique h1)
  rw [he] at hv'
  exact next_order hv'

theorem symmetric {a : M} (hp : pencilPolynomial T.A T.B p = C a * p)
    (hl : p.eval l ≠ 0) (hr : p.eval r ≠ 0) (hs : ∀ i : ℕ, p.eval (i : M) ≠ 0) :
    p = p.map J.swap := by
  let q := p.map J.swap
  have hp' := eigen_of_eq (T := T) J hp
  have hq : J.Eigen T q (J.t * J.swap a) := w.reflect hp
  obtain ⟨hh,_,hu,hg⟩ := w.units hp' hl hr hs
  have h0 : J.Good (q.eval l) := by
    unfold q
    rw [← w.exchange,eval_map_apply]
    exact hu.swap
  have hv (i : ℕ) : q.eval (i : M) = J.swap (p.eval (i : M)) := by
    simpa only [map_natCast] using eval_map_apply (p := p) J.swap (i : M)
  have h1 (i : ℕ) : J.Good (q.eval (i : M)) := by
    rw [hv]
    exact (hg i).swap
  have h2 (n : ℕ) (i : ℕ) :
      J.Reg ((p.eval (i : M) - q.eval (i : M))/J.t^n) := by
    induction n generalizing i with
    | zero =>
      rw [pow_zero,div_one]
      exact (hg i).reg.sub (h1 i).reg
    | succ n ih =>
      by_cases hn : n = 0
      · apply next_order
        rw [hn,pow_zero,div_one,hv]
        obtain ⟨b,hb,_⟩ := hg i
        simpa only [sub_self] using hb.sub hb.swap
      · exact w.improve hp' hq hh h0 h1 hn ih i
  exact nat_ext (fun i => sub_eq_zero.mp (J.all_orders (fun n => h2 n i)))

end Ivrii.Formal.SeriesChart.Fold
