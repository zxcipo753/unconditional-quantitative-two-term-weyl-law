module
public import TwoTermWeylLawLean.R9Ivrii.AlternatingCut

/-! # A long orbit in every small-index point stabilizer, including degree six -/
public section
namespace Ivrii.Formal
open Equiv Equiv.Perm Function
variable {m : ℕ}

theorem long_cycle (hm : 4 ≤ m) (hl : m ≤ 6) (b : Fin m) :
    ∃ p : Perm (Fin m), p b = b ∧ p^(m-1) = 1 ∧ p^2 ≠ 1 := by
  have ex : ∃ (p : Perm (Fin m)) (a : Fin m), p a = a ∧ p^(m-1) = 1 ∧ p^2 ≠ 1 := by
    interval_cases m
    · refine ⟨swap 0 1 * swap 1 2,3,rfl,?_,?_⟩
      · ext i; fin_cases i <;> rfl
      · exact fun he => (show (2 : Fin 4) ≠ 0 by decide) (Equiv.congr_fun he 0)
    · refine ⟨swap 0 1 * swap 1 2 * swap 2 3,4,rfl,?_,?_⟩
      · ext i; fin_cases i <;> rfl
      · exact fun he => (show (2 : Fin 5) ≠ 0 by decide) (Equiv.congr_fun he 0)
    · refine ⟨swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4,5,rfl,?_,?_⟩
      · ext i; fin_cases i <;> rfl
      · exact fun he => (show (2 : Fin 6) ≠ 0 by decide) (Equiv.congr_fun he 0)
  obtain ⟨p,a,ha,hp,hq⟩ := ex
  let f := MulAut.conj (swap a b)
  refine ⟨f p,?_,by rw [← map_pow,hp,map_one],?_⟩
  · change (swap a b * p * (swap a b)⁻¹) b = b
    rw [mul_apply,mul_apply,swap_inv,swap_apply_right,ha,swap_apply_left]
  · rw [← map_pow,← map_one f,f.injective.ne_iff]
    exact hq

theorem long_moves (hm : 4 ≤ m) (hl : m ≤ 6) (p : Perm (Fin m))
    (hp : p^(m-1) = 1) (hq : p^2 ≠ 1) :
    ∃ k, p k = k ∧ ∀ i j, i ≠ k → j ≠ k → ∃ l : ℕ, (p^l) i = j := by
  classical
  obtain ⟨x,hx⟩ : ∃ x, (p^2) x ≠ x := by
    by_contra! h
    exact hq (Equiv.ext h)
  have iter (i : ℕ) : (p^i) x = p^[i] x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ',mul_apply,ih,iterate_succ_apply']
  have hper : IsPeriodicPt p (m-1) x := by
    change p^[m-1] x = x
    rw [← iter,hp]; rfl
  have hv := hper.minimalPeriod_dvd
  have hle := hper.minimalPeriod_le (by omega)
  have hne : ¬ minimalPeriod p x ∣ 2 := by
    intro he
    apply hx
    rw [iter]
    exact isPeriodicPt_iff_minimalPeriod_dvd.mpr he
  have he : minimalPeriod p x = m-1 := by
    have hh : ∀ d : ℕ, d ≤ m-1 → d ∣ m-1 → ¬ d ∣ 2 → d = m-1 := by
      interval_cases m <;> intro d hd <;> interval_cases d <;> decide
    exact hh _ hle hv hne
  let v := fun i : Fin (m-1) => (p^i.val) x
  have hi : Injective v := by
    intro i j hij
    unfold v at hij
    rw [iter,iter] at hij
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (he.symm ▸ i.isLt) (he.symm ▸ j.isLt)).mp hij)
  have hn : ¬ Surjective v := fun hs => by
    have hc := Fintype.card_le_of_surjective v hs
    rw [Fintype.card_fin,Fintype.card_fin] at hc
    omega
  unfold Surjective at hn
  push Not at hn
  obtain ⟨k,hk⟩ := hn
  have cover (y : Fin m) (hy : y ≠ k) : ∃ i, v i = y := by
    have ho : Function.Surjective (fun i : Fin (m-1) => (⟨v i,hk i⟩ : {z // z ≠ k})) := by
      refine ((Fintype.bijective_iff_injective_and_card _).mpr ?_).2
      refine ⟨fun i j h => hi (congrArg Subtype.val h),?_⟩
      rw [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_unique]
    obtain ⟨i,hy'⟩ := ho ⟨y,hy⟩
    exact ⟨i,congrArg Subtype.val hy'⟩
  refine ⟨k,?_,?_⟩
  · by_contra h
    obtain ⟨i,he'⟩ := cover _ h
    by_cases h0 : i.val = 0
    · have hx' : x = p k := by simpa [v,h0] using he'
      apply hk ⟨m-2,by omega⟩
      apply p.injective
      change p ((p^(m-2)) x) = p k
      rw [← mul_apply,← pow_succ',show m-2+1 = m-1 by omega,hp]
      exact hx'
    apply hk ⟨i.val-1,by omega⟩
    apply p.injective
    change p ((p^(i.val-1)) x) = p k
    rw [← mul_apply,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ i.val)]
    exact he'
  intro i j hi' hj
  obtain ⟨u,rfl⟩ := cover i hi'
  obtain ⟨w,rfl⟩ := cover j hj
  refine ⟨w.val+(m-1-u.val),?_⟩
  unfold v
  rw [← mul_apply,← pow_add,Nat.add_assoc,Nat.sub_add_cancel u.isLt.le,pow_add,hp,mul_one]

end Ivrii.Formal
