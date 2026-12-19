module
public import TwoTermWeylLawLean.R7Denominators

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)

/-- A list shorter than the mirror dimension has a common level
direction on which the momentum is nonzero. -/
theorem blind_direction [IsDomain A] [Algebra A F] [IsFractionRing A F]
    (hd : 1 ≤ d) {i : ℕ} (hi : i ∈ Icc 1 q) (f : Fin m → A) (hm : m < d-1) :
    ∃ x, (∀ r, rate (D:=D) (algebraMap A F) x (f r) = 0) ∧
      (algebraMap A F ∘ p.form i) ⬝ᵥ x ≠ 0 := by
  by_contra! hn
  obtain ⟨h,hh,u,hu⟩ := cleared (F:=F) (p.form i) (fun r a => D a (f r)) hn
  exact hm.not_ge (p.pfaff_bound hd (algebraMap A F) (IsFractionRing.injective A F) hi hh f u hu)

theorem stationary_split (j : A →+* F) {i : ℕ} {f : A} (hf : f ∈ p.endpoint j i)
    {x z} (hx : p.posMap j i z = p.posMap j i x) :
    rate (D:=D) j z f = rate (D:=D) j x f := by
  have h := hf (z-x) (by rw [map_sub,hx,sub_self])
  rwa [rate,dotProduct_sub,sub_eq_zero] at h

/-- Hold one contact fixed and additionally freeze any fewer than
d−1 observables at the other contact. The flight still varies. -/
theorem constrained_flight [IsDomain A] [Algebra A F] [IsFractionRing A F]
    (hd : 1 ≤ d) {i : ℕ} (hi : i ∈ Icc 1 q) (f : Fin m → A) (hm : m < d-1)
    {s t : ℕ} (hst : let k := if i=q then 1 else i+1
      (s=i ∧ t=k) ∨ (s=k ∧ t=i))
    (hf : ∀ r, f r ∈ p.endpoint (algebraMap A F) s) :
    ∃ z, p.posMap (algebraMap A F) t z = 0 ∧
      (∀ r, rate (D:=D) (algebraMap A F) z (f r) = 0) ∧
      rate (D:=D) (algebraMap A F) z (p.l i) ≠ 0 := by
  let j := algebraMap A F
  have hj := IsFractionRing.injective A F
  have hs : s ∈ Icc 1 q := by
    rcases hst with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact hi
    exact cyclic_mem hi
  obtain ⟨x,hx,hx'⟩ := p.blind_direction (F:=F) hd hs f hm
  obtain ⟨z,ha,hb⟩ : ∃ z, p.posMap j s z = p.posMap j s x ∧ p.posMap j t z = 0 := by
    rcases hst with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨z,ha,hb⟩ := p.split_positions hd j hj hi x 0
      exact ⟨z,ha,hb.trans (map_zero _)⟩
    obtain ⟨z,ha,hb⟩ := p.split_positions hd j hj hi 0 x
    exact ⟨z,hb,ha.trans (map_zero _)⟩
  refine ⟨z,hb,fun r => (p.stationary_split j (hf r) ha).trans (hx r),?_⟩
  have hz : (j ∘ p.form s) ⬝ᵥ z ≠ 0 := by
    rw [form,← p.momentum_eval,ha,p.momentum_eval]
    exact hx'
  rw [p.rate_eq j z hi]
  rcases hst with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [p.momentum_fix j _ hb,zero_sub]
    exact neg_ne_zero.mpr hz
  rw [p.momentum_fix j _ hb,sub_zero]
  exact hz

end Path
end Weyl.Jet.Infinite
