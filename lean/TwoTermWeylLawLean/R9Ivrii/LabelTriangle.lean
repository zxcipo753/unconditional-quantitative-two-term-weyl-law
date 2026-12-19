module
public import TwoTermWeylLawLean.R9Ivrii.LongOrbit

/-! # Triangles in pair orbits for two labellings of a symmetric extension -/
public section
namespace Ivrii.Formal
open Equiv Equiv.Perm
variable {m : ℕ}

theorem fixed_transport (f : Perm (Fin m) ≃* Perm (Fin m)) (b k : Fin m)
    (h : ∀ p, f p b = b → p k = k) : ∀ p, p k = k → f p b = b := by
  let v (i : Fin m) := f (swap k i) b
  have inj : Function.Injective v := by
    intro i j he
    have he' : f (swap k j * swap k i) b = b := by
      change f (swap k i) b = f (swap k j) b at he
      rw [map_mul,mul_apply,he,← mul_apply,← map_mul,swap_mul_self,map_one]; rfl
    have hh := h _ he'
    rw [mul_apply,swap_apply_left] at hh
    exact (swap k j).injective (hh.trans (swap_apply_right k j).symm)
  intro p hp
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj (f p b)
  have hv : f (swap k i * p) b = b := by
    rw [map_mul,mul_apply,← hi]
    unfold v
    rw [← mul_apply,← map_mul,swap_mul_self,map_one]; rfl
  have hh := h _ hv
  rw [mul_apply,hp,swap_apply_left] at hh
  subst i
  rw [← hi]
  unfold v
  rw [swap_eq_one_iff.mpr rfl,map_one]; rfl

@[expose] def TriangleAction (f : Perm (Fin m) ≃* Perm (Fin m)) (b a j : Fin m) :=
  ∃ (d : Fin m) (p q : Perm (Fin m)), f p b = b ∧ f q b = b ∧
    p a = j ∧ p j = d ∧ q a = d ∧ q j = a

theorem fixed_triangle (hm : 4 ≤ m) (f : Perm (Fin m) ≃* Perm (Fin m)) (b a j k : Fin m)
    (haj : a ≠ j) (hx : ∃ p, f p b = b ∧ p a = j)
    (h : ∀ p, f p b = b → p k = k) : TriangleAction f b a j := by
  obtain ⟨p,hp,rfl⟩ := hx
  have hk := h p hp
  have ha : a ≠ k := fun he => haj (by rw [he,hk])
  have hj : p a ≠ k := fun he => ha (p.injective (he.trans hk.symm))
  let S : Finset (Fin m) := {a,p a,k}
  have hc : S.card ≤ 3 := Finset.card_le_three
  obtain ⟨d,hd⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (Finset.univ : Finset (Fin m)).card by
      rw [Finset.card_univ,Fintype.card_fin]; omega)
  obtain ⟨hda,hdj,hdk⟩ : d ≠ a ∧ d ≠ p a ∧ d ≠ k := by simpa [S] using hd.2
  let t := swap a (p a) * swap (p a) d
  have ht : f t b = b := fixed_transport f b k h t (by
    unfold t
    rw [mul_apply,swap_apply_of_ne_of_ne hj.symm hdk.symm,
      swap_apply_of_ne_of_ne ha.symm hj.symm])
  have ht1 : t a = p a := by simp [t,mul_apply,swap_apply_of_ne_of_ne haj hda.symm]
  have ht2 : t (p a) = d := by simp [t,mul_apply,swap_apply_of_ne_of_ne hda hdj]
  refine ⟨d,t,t*t,ht,by rw [map_mul,mul_apply,ht,ht],ht1,ht2,by rw [mul_apply,ht1,ht2],?_⟩
  rw [mul_apply,ht2]
  simp [t,mul_apply]

theorem label_triangle (hm : 4 ≤ m) (f : Perm (Fin m) ≃* Perm (Fin m)) (b a j : Fin m)
    (haj : a ≠ j) (hx : ∃ p, f p b = b ∧ p a = j) : TriangleAction f b a j := by
  by_cases h : 7 ≤ m
  · obtain ⟨k,hk⟩ := stabilizer_transport h f.symm b
    exact fixed_triangle hm f b a j k haj hx (fun p hp => by
      simpa using (hk (f p)).mpr hp)
  obtain ⟨p,hp,h1,h2⟩ := long_cycle hm (by omega) b
  let t := f.symm p
  have ht : f t b = b := by simp [t,hp]
  obtain ⟨k,hk,hmove⟩ := long_moves hm (by omega) t
    (by rw [show t = f.symm p from rfl,← map_pow,h1,map_one])
    (by rw [show t = f.symm p from rfl,← map_pow,← map_one f.symm,f.symm.injective.ne_iff]; exact h2)
  by_cases hf : ∀ u, f u b = b → u k = k
  · exact fixed_triangle hm f b a j k haj hx hf
  push Not at hf
  obtain ⟨u,hu,huk⟩ := hf
  have powfix (l : ℕ) : f (t^l) b = b := by
    induction l with
    | zero => rw [pow_zero,map_one]; rfl
    | succ l ih => rw [pow_succ,map_mul,mul_apply,ht,ih]
  have reach (i : Fin m) : ∃ v, f v b = b ∧ v k = i := by
    by_cases he : i = k
    · exact ⟨1,by rw [map_one];rfl,he.symm⟩
    obtain ⟨l,hl⟩ := hmove _ _ huk he
    exact ⟨t^l*u,by rw [map_mul,mul_apply,hu,powfix],hl⟩
  have pair (i j' : Fin m) (hij : i ≠ j') : ∃ v, f v b = b ∧ v a = i ∧ v j = j' := by
    obtain ⟨v,hv,hva⟩ := reach a
    obtain ⟨w,hw,hwi⟩ := reach i
    have h1 : v⁻¹ j ≠ k := fun he => haj ((hva.symm.trans (v.symm_apply_eq.mp he).symm))
    have h2 : w⁻¹ j' ≠ k := fun he => hij ((hwi.symm.trans (w.symm_apply_eq.mp he).symm))
    obtain ⟨l,hl⟩ := hmove _ _ h1 h2
    have hk' : (t^l) k = k := by
      clear hl
      induction l with
      | zero => rfl
      | succ l ih => rw [pow_succ,mul_apply,hk,ih]
    refine ⟨w*(t^l*v⁻¹),?_,?_,?_⟩
    · rw [map_mul,map_mul,map_inv,mul_apply,mul_apply,show (f v)⁻¹ b = b from
        (f v).symm_apply_eq.mpr hv.symm,powfix,hw]
    · rw [mul_apply,mul_apply,← hva,show v⁻¹ (v k) = k from v.symm_apply_apply _,hk',hwi]
    rw [mul_apply,mul_apply,hl]
    exact w.apply_symm_apply _
  obtain ⟨d,hda,hdj⟩ := exists_third (by omega : 3 ≤ m) (i := a) (j := j)
  obtain ⟨v,hv,hv1,hv2⟩ := pair j d hdj.symm
  obtain ⟨w,hw,hw1,hw2⟩ := pair d a hda
  exact ⟨d,v,w,hv,hw,hv1,hv2,hw1,hw2⟩

end Ivrii.Formal
