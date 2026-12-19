module
public import TwoTermWeylLawLean.R9Ivrii.SwapImage

/-! # Recognizing point stabilizers via the transpositions through one point -/
public section
noncomputable section
namespace Ivrii.Formal
open Equiv Equiv.Perm
variable {m : ℕ} {α : Type} [DecidableEq α]

theorem star_overlap {i j k a b c d : Fin m} (f : Perm (Fin m) ≃* Perm (Fin m))
    (hj : i ≠ j) (hk : i ≠ k)
    (hs : f (swap i j) = swap a b) (ht : f (swap i k) = swap c d) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_contra! he
  have hfix : swap a b c = c := swap_apply_of_ne_of_ne (Ne.symm he.1) (Ne.symm he.2.2.1)
  have hfix' : swap a b d = d := swap_apply_of_ne_of_ne (Ne.symm he.2.1) (Ne.symm he.2.2.2)
  by_cases h : j = k
  · subst k
    have := congrArg (fun p : Perm (Fin m) => p c) (ht.symm.trans hs)
    rw [swap_apply_left,hfix] at this
    exact hj (swap_eq_one_iff.mp (f.injective (by rw [ht,this,swap_eq_one_iff.mpr rfl,map_one])))
  have hcomm : swap i j * swap i k = swap i k * swap i j := by
    apply f.injective
    rw [map_mul,map_mul,hs,ht,mul_swap_eq_swap_mul (swap a b),hfix,hfix']
  have hx := congrArg (fun p : Perm (Fin m) => p i) hcomm
  simp only [mul_apply,swap_apply_left,swap_apply_of_ne_of_ne (Ne.symm hk) (Ne.symm h),
    swap_apply_of_ne_of_ne (Ne.symm hj) h] at hx
  exact h hx.symm

theorem star_center (hm : 7 ≤ m) (f : Perm (Fin m) ≃* Perm (Fin m)) (i : Fin m) :
    ∃ a, ∀ x, (∀ j, i ≠ j → f (swap i j) x ≠ x) ↔ x = a := by
  obtain ⟨j,k,hj,hk,hjk⟩ : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩,⟨2,by omega⟩,by simp only [Ne,Fin.ext_iff]; omega,by simp only [Ne,Fin.ext_iff]; omega,by simp only [Ne,Fin.ext_iff]; omega⟩
    by_cases h' : i.val = 1
    · exact ⟨⟨0,by omega⟩,⟨2,by omega⟩,by simp only [Ne,Fin.ext_iff]; omega,by simp only [Ne,Fin.ext_iff]; omega,by simp only [Ne,Fin.ext_iff]; omega⟩
    exact ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp only [Ne,Fin.ext_iff]; omega,by simp only [Ne,Fin.ext_iff]; omega,by simp only [Ne,Fin.ext_iff]; omega⟩
  obtain ⟨a,b,c,hab,hac,hs,ht⟩ :
      ∃ a b c, a ≠ b ∧ a ≠ c ∧ f (swap i j) = swap a b ∧ f (swap i k) = swap a c := by
    obtain ⟨a,b,hab,hs⟩ := image_swap hm f hj
    obtain ⟨c,d,hcd,ht⟩ := image_swap hm f hk
    rcases star_overlap f hj hk hs ht with h|h|h|h
    · subst c; exact ⟨a,b,d,hab,hcd,hs,ht⟩
    · subst d; exact ⟨a,b,c,hab,hcd.symm,hs,ht.trans (swap_comm _ _)⟩
    · subst c; exact ⟨b,a,d,hab.symm,hcd,hs.trans (swap_comm _ _),ht⟩
    · subst d; exact ⟨b,a,c,hab.symm,hcd.symm,hs.trans (swap_comm _ _),ht.trans (swap_comm _ _)⟩
  have hbc : b ≠ c := by
    rintro rfl
    have hx := Equiv.congr_fun (f.injective (hs.trans ht.symm)) i
    exact hjk (by simpa using hx)
  have hother : f (swap j k) = swap b c := by
    have h0 := swap_apply_apply (swap i j) i k
    rw [swap_apply_left,swap_apply_of_ne_of_ne (Ne.symm hk) (Ne.symm hjk)] at h0
    rw [h0,map_mul,map_mul,map_inv,hs,ht,← swap_apply_apply,swap_apply_left,
      swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc)]
  refine ⟨a,fun x => ⟨fun hh => ?_,?_⟩⟩
  · have h1 := hh j hj
    have h2 := hh k hk
    rw [hs] at h1
    rw [ht] at h2
    by_contra h
    have hx : x = b := by by_contra hb; exact h1 (swap_apply_of_ne_of_ne h hb)
    exact h2 (swap_apply_of_ne_of_ne h (hx ▸ hbc))
  rintro rfl l hl
  obtain ⟨d,e,hde,hu⟩ := image_swap hm f hl
  have h1 := star_overlap f hj hl hs hu
  have h2 := star_overlap f hk hl ht hu
  rw [hu]
  by_cases hd : x = d
  · subst d; rw [swap_apply_left]; exact hde.symm
  by_cases he : x = e
  · subst e; rw [swap_apply_right]; exact hde
  have h3 : swap d e = swap b c := by
    rcases (show d = b ∧ e = c ∨ e = b ∧ d = c by grind) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact swap_comm _ _
  have hx := Equiv.congr_fun (f.injective (hu.trans (h3.trans hother.symm))) i
  rw [swap_apply_left,swap_apply_of_ne_of_ne hj hk] at hx
  exact (hl hx.symm).elim

theorem stabilizer_transport (hm : 7 ≤ m) (f : Perm (Fin m) ≃* Perm (Fin m)) (i : Fin m) :
    ∃ a, ∀ p, f p a = a ↔ p i = i := by
  obtain ⟨a,ha⟩ := star_center hm f i
  refine ⟨a,fun p => ⟨fun h => ?_,fun h => ?_⟩⟩
  · by_contra he
    obtain ⟨j,hj,hj'⟩ : ∃ j, i ≠ j ∧ p i ≠ j := by
      have hh : ({i,p i} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_univ,Fintype.card_fin]
        exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by rw [Finset.card_singleton]; omega)
      obtain ⟨j,_,hh'⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
      simp at hh'
      exact ⟨j,Ne.symm hh'.1,Ne.symm hh'.2⟩
    have hall (k : Fin m) (hk : p i ≠ k) : f (swap (p i) k) a ≠ a := by
      obtain ⟨l,rfl⟩ := p.surjective k
      rw [swap_apply_apply,map_mul,map_mul,map_inv,mul_apply,mul_apply,
        show (f p)⁻¹ a = a from (f p).symm_apply_eq.mpr h.symm]
      exact fun hx => (ha a).mpr rfl l (fun heq => hk (congrArg p heq))
        ((f p).injective (hx.trans h.symm))
    obtain ⟨u,v,hu,hv⟩ := image_swap hm f hj
    obtain ⟨x,y,hx,hy⟩ := image_swap hm f he
    obtain ⟨z,w,hz,hw⟩ := image_swap hm f hj'
    have h1 := (ha a).mpr rfl j hj
    have h2 := hall i he
    have h3 := hall j hj'
    have heq := swap_apply_apply (swap (p i) i) (p i) j
    rw [swap_apply_left,swap_apply_of_ne_of_ne hj'.symm hj.symm] at heq
    have hc := congrArg f heq
    rw [map_mul,map_mul,map_inv,hv,hy,hw,← swap_apply_apply] at hc
    rw [hv,hc] at h1
    rw [hy] at h2
    rw [hw] at h3
    have h4 : swap x y ≠ swap z w := by
      rw [← hy,← hw,f.injective.ne_iff]
      intro he'
      exact hj (by simpa using Equiv.congr_fun he' (p i))
    have hxy : a = x ∨ a = y := by
      by_contra! hn; exact h2 (swap_apply_of_ne_of_ne hn.1 hn.2)
    have hzw : a = z ∨ a = w := by
      by_contra! hn; exact h3 (swap_apply_of_ne_of_ne hn.1 hn.2)
    have h5 : ¬ (x = w ∧ y = z) := by rintro ⟨rfl,rfl⟩; exact h4 (swap_comm _ _)
    have h6 : ¬ (x = z ∧ y = w) := by rintro ⟨rfl,rfl⟩; exact h4 rfl
    apply h1
    apply swap_apply_of_ne_of_ne <;> rw [swap_apply_def] <;> split_ifs <;> grind
  · apply (ha _).mp
    intro j hj
    obtain ⟨l,rfl⟩ := p.surjective j
    have hl : i ≠ l := by rintro rfl; exact hj h.symm
    rw [← h,swap_apply_apply,map_mul,map_mul,map_inv,mul_apply,mul_apply,show (f p)⁻¹ (f p a) = a from (f p).symm_apply_apply a]
    exact (f p).injective.ne ((ha a).mpr rfl l hl)

end Ivrii.Formal
