module
public import TwoTermWeylLawLean.R9Ivrii.ContactSymmetry

/-! # A quadratic element in a symmetric splitting field at an ordinary tangent -/

public section
noncomputable section
namespace Ivrii.Formal
open Polynomial Equiv

variable {K N E : Type} [Field K] [Field N] [Field E] [Algebra K N]
    {m : ℕ} {f : K[X]} {x : Fin m → N}

theorem quadratic_lift {T : Type} [Field T] (j : K →+* T) {a : K} {b : N}
    (hb : b^2 = algebraMap K N a) {s : T} (hs : s^2 = j a) :
    let _ : Algebra K T := j.toAlgebra
    Nonempty (IntermediateField.adjoin K ({b} : Set N) →ₐ[K] T) := by
  let _ : Algebra K T := j.toAlgebra
  let p := X^2 - C a
  have hp : p.Monic := monic_X_pow_sub_C a (by decide)
  have h0 : aeval b p = 0 := by rw [show p = _ from rfl,map_sub,map_pow,aeval_X,aeval_C,hb,sub_self]
  have he : p.map j = (X - C s)*(X - C (-s)) := by
    unfold p
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,← hs,map_pow,map_neg]
    ring
  have hsplit : (p.map j).Splits := he.symm ▸ (Splits.X_sub_C s).mul (Splits.X_sub_C (-s))
  apply IntermediateField.nonempty_algHom_adjoin_of_splits
  rintro t ht
  obtain rfl : t = b := ht
  exact ⟨⟨p,hp,h0⟩,hsplit.of_dvd (Polynomial.map_ne_zero hp.ne_zero)
    (map_dvd _ (minpoly.dvd K _ h0))⟩

theorem lifted_swap [CharZero K] [CharZero E] (hd : 2 ≤ m) (hf : f ≠ 0) (hx : Function.Injective x)
    (hsplit : f.map (algebraMap K N) = C (algebraMap K N f.leadingCoeff) *
      ∏ j, (X - C (x j))) (hg : Algebra.adjoin K (Set.range x) = ⊤)
    (j : K →+* FractionRing (PowerSeries E)) {p : Polynomial (PowerSeries E)} (hp : p.Monic)
    {y : E} {ts : List E} (hn : ts.Nodup) (ht : y ∉ ts)
    (hred : p.map PowerSeries.constantCoeff = (X - C y)^2 * (ts.map (fun t => X - C t)).prod)
    (hord : PowerSeries.coeff 1 (p.eval (PowerSeries.C y)) ≠ 0)
    (hpull : f.map j = C (j f.leadingCoeff) *
      p.map (algebraMap (PowerSeries E) (FractionRing (PowerSeries E))))
    {a : K} {b : N} (hb : b^2 = algebraMap K N a)
    {s : FractionRing (PowerSeries E)} (hs : s^2 = j a) :
    ∃ (σ : N ≃ₐ[K] N) (r t : Fin m), σ b = b ∧ r ≠ t ∧ ∀ k, σ (x k) = x (swap r t k) := by
  let T := FractionRing (PowerSeries E)
  let _ : Algebra K T := j.toAlgebra
  let H := IntermediateField.adjoin K ({b} : Set N)
  obtain ⟨w⟩ := quadratic_lift j hb hs
  let _ : CharZero H := charZero_of_injective_algebraMap (algebraMap K H).injective
  let g := f.map (algebraMap K H)
  have he : g.map (algebraMap H N) = f.map (algebraMap K N) := by
    unfold g
    rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq K H N]
  have hgen : Algebra.adjoin H (Set.range x) = ⊤ := by
    apply top_unique
    intro z _
    have hz : z ∈ Algebra.adjoin K (Set.range x) := by rw [hg]; trivial
    have hh : Algebra.adjoin K (Set.range x) ≤
        (Algebra.adjoin H (Set.range x)).restrictScalars K := by
      rw [Algebra.Subalgebra.restrictScalars_adjoin]
      exact le_sup_right
    exact hh hz
  have hfac : g.map (algebraMap H N) = C (algebraMap H N g.leadingCoeff) *
      ∏ k, (X - C (x k)) := by
    rw [he,hsplit,show g = _ from rfl,leadingCoeff_map,← IsScalarTower.algebraMap_apply]
  have hmap : g.map w.toRingHom = C (w g.leadingCoeff) * p.map (algebraMap (PowerSeries E) T) := by
    have hw : w.toRingHom.comp (algebraMap K H) = j := RingHom.ext fun z => w.commutes z
    unfold g
    rw [Polynomial.map_map,hw,leadingCoeff_map,w.commutes]
    exact hpull
  obtain ⟨σ,r,t,hrt,hr,ht',hrest⟩ := galois_has_transposition_of_ordinary_tangent hd
    (show g ≠ 0 from Polynomial.map_ne_zero hf) hx hfac hgen w.toRingHom hp hn ht hred hord hmap
  refine ⟨σ.restrictScalars K,r,t,σ.commutes ⟨b,IntermediateField.mem_adjoin_simple_self K b⟩,
    hrt,fun k => ?_⟩
  change σ (x k) = _
  by_cases hk : k = r
  · rw [hk,swap_apply_left,hr]
  by_cases hk' : k = t
  · rw [hk',swap_apply_right,ht']
  rw [swap_apply_of_ne_of_ne hk hk',hrest k hk hk']

theorem fixed_of_swap {a : K} {b : N} (hb : b^2 = algebraMap K N a)
    (ρ : (N ≃ₐ[K] N) ≃* Perm (Fin m)) {σ : N ≃ₐ[K] N} (hσ : σ b = b)
    {r t : Fin m} (hne : r ≠ t) (hs : ρ σ = swap r t) (τ : N ≃ₐ[K] N) : τ b = b := by
  have sign (u : N ≃ₐ[K] N) : u b = b ∨ u b = -b := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,hb,u.commutes]
  have hsw (i j : Fin m) (hij : i ≠ j) : (ρ.symm (swap i j)) b = b := by
    obtain ⟨π,hπ⟩ := isConj_iff.mp (Perm.isConj_swap hne hij)
    rw [← hπ,← hs,map_mul,map_mul,ρ.symm_apply_apply,map_inv]
    let u := ρ.symm π
    change u (σ (u⁻¹ b)) = b
    have he : σ (u⁻¹ b) = u⁻¹ b := by
      rcases sign u⁻¹ with h|h
      · rw [h,hσ]
      · rw [h,map_neg,hσ]
    rw [he]
    exact u.apply_symm_apply b
  have hall (π : Perm (Fin m)) : (ρ.symm π) b = b := by
    induction π using Perm.swap_induction_on with
    | one => rw [map_one]; rfl
    | swap_mul f i j hij ih =>
      rw [map_mul]
      exact (congrArg (ρ.symm (swap i j)) ih).trans (hsw i j hij)
  simpa only [ρ.symm_apply_apply] using hall (ρ τ)

end Ivrii.Formal
