module
public import TwoTermWeylLawLean.R8Translation

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]


variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)
variable (hj : Function.Injective j)
include hj

theorem tangent_break (hd : 2 ≤ d) {k : ℕ} (hk : k ∈ Icc 1 q) :
    ∃ i ∈ Icc 1 q, i ≠ k ∧ p.l i ∉ p.angular j i := by
  by_contra! h
  let r := if k=q then 1 else k+1
  have hr : r ∈ Icc 1 q := cyclic_mem hk
  obtain ⟨x,hx⟩ := p.momentum_active hd j hj hr
  let v := p.posMap j r x
  let T := fun i => (j ∘ p.jump i) ⬝ᵥ v = 0
  have ht : T r := p.normal_map j hr x
  have step (i : ℕ) (hi : i ∈ Icc 1 q) (he : i ≠ k) (hv : T i) :
      T (if i=q then 1 else i+1) :=
    p.common_tangent j hj (by omega) hi (h i hi he) v hv
  have hk1 := hk.1
  have hk2 := hk.2
  have high (i : ℕ) (hi : k < i) (hi' : i ≤ q) : T i := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases he : i=k
      · subst i
        simpa [r,show k ≠ q by omega] using ht
      simpa only [ite_eq_right (show i ≠ q by omega)] using
        step i ⟨by omega,by omega⟩ he (ih (by omega) (by omega))
  have h1 : T 1 := by
    by_cases he : k=q
    · simpa [r,he] using ht
    simpa using step q ⟨by omega,le_rfl⟩ (Ne.symm he) (high q (by omega) le_rfl)
  have hall (i : ℕ) (hi : i ∈ Icc 1 q) : T i := by
    induction i with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hi.1)
    | succ i ih =>
      have hq := hi.2
      by_cases hz : i=0
      · subst i; exact h1
      by_cases he : i=k
      · exact high _ (by omega) hq
      have hm : i ∈ Icc 1 q := ⟨by omega,by omega⟩
      simpa only [ite_eq_right (show i ≠ q by omega)] using step i hm he (ih hm)
  apply hx
  rw [form,← p.momentum_eval,p.translated_projection j v hall _ ((Nat.sub_le _ _).trans hr.2)]
  exact p.no_drift j hj (by omega) v hall

theorem angular_escape [IsDomain A] [CharZero A] (hd : 2 ≤ d) {k : ℕ}
    (hk : k ∈ Icc 1 q) :
    ∃ i ∈ Icc 1 q, i ≠ k ∧ Transcendental (p.angular j i) (p.l i) := by
  obtain ⟨i,hi,he,hn⟩ := p.tangent_break j hj hd hk
  obtain ⟨x,hx,hr⟩ := not_forall.mp hn |>.imp fun _ h => not_imp.mp h
  exact ⟨i,hi,he,transcendence j hj (rate (D:=D) j x) (rate_add j x) (rate_mul j x)
    (p.angular j i) (fun _ h => h x hx) hr⟩

end Path
end Weyl.Jet.Infinite
