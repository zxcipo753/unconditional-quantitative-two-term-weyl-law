module
public import TwoTermWeylLawLean.R9Ivrii.PrimitiveFactor

/-! ## A factor larger than the degree loss has a finite branch

Reduction need not preserve the leading coefficient. A residual point on
the specified factor respects every polynomial relation containing that
factor. Simplicity is needed only at such residual points. -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal.NullArc

variable {K T : Type} [Field K] [Field T] [Algebra (PowerSeries K) T]
    [IsFractionRing (PowerSeries K) T] {F Q : Polynomial (PowerSeries K)}

theorem residue_degree (hF : F ≠ 0) (hd : Q ∣ F)
    (h : F.natDegree < (F.map PowerSeries.constantCoeff).natDegree + Q.natDegree) :
    0 < (Q.map PowerSeries.constantCoeff).natDegree := by
  obtain ⟨R,rfl⟩ := hd
  have hq := left_ne_zero_of_mul hF
  have hr := right_ne_zero_of_mul hF
  rw [Polynomial.map_mul,natDegree_mul hq hr] at h
  have h1 := natDegree_mul_le (p := Q.map PowerSeries.constantCoeff)
    (q := R.map PowerSeries.constantCoeff)
  have h2 := natDegree_map_le (f := PowerSeries.constantCoeff) (p := R)
  omega

theorem simple_divisor {t : K} (hd : Q ∣ F) (hQ : eval₂ PowerSeries.constantCoeff t Q = 0)
    (hs : eval₂ PowerSeries.constantCoeff t (derivative F) ≠ 0) :
    eval₂ PowerSeries.constantCoeff t (derivative Q) ≠ 0 := by
  obtain ⟨R,rfl⟩ := hd
  intro he
  apply hs
  rw [derivative_mul,eval₂_add,eval₂_mul,eval₂_mul,hQ,he,zero_mul,zero_mul,zero_add]

theorem finite_branch [IsAlgClosed K] {p : T[X]} (hp : p ≠ 0) (hF : F ≠ 0)
    (hd : p ∣ F.map (algebraMap (PowerSeries K) T))
    (h : F.natDegree < (F.map PowerSeries.constantCoeff).natDegree + p.natDegree)
    (hs : ∀ t : K, (∀ R : Polynomial (PowerSeries K),
      p ∣ R.map (algebraMap (PowerSeries K) T) → eval₂ PowerSeries.constantCoeff t R = 0) →
      eval₂ PowerSeries.constantCoeff t (derivative F) ≠ 0) :
    ∃ x : PowerSeries K, p.IsRoot (algebraMap (PowerSeries K) T x) := by
  obtain ⟨Q,b,hq,hb,he,hn⟩ := primitive_factor (S := PowerSeries K) p hp
  have ht := primitive_divides hq he hb hd
  rw [← hn] at h
  have hh := residue_degree hF ht h
  obtain ⟨t,h0⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hh).ne'
  rw [IsRoot.def,eval_map] at h0
  have hrel (R : Polynomial (PowerSeries K)) (hr : p ∣ R.map (algebraMap (PowerSeries K) T)) :
      eval₂ PowerSeries.constantCoeff t R = 0 := by
    obtain ⟨u,rfl⟩ := primitive_divides hq he hb hr
    rw [eval₂_mul,h0,zero_mul]
  obtain ⟨x,hx,_⟩ := lift_simple_root h0 (simple_divisor ht h0 (hs t hrel))
  have hx' := congrArg (algebraMap (PowerSeries K) T) (show eval x Q = 0 from hx)
  rw [← eval₂_at_apply,eval₂_eq_eval_map,he,eval_mul,eval_C,map_zero] at hx'
  exact ⟨x,(mul_eq_zero.mp hx').resolve_left hb⟩

end Ivrii.Formal.NullArc
