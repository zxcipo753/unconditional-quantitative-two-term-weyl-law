module

public import Mathlib

@[expose] public section
noncomputable section

open Set Filter Polynomial

namespace Weyl
namespace RealQE

inductive RSign where
  | neg
  | zero
  | pos
  deriving DecidableEq

def rsign (x : ℝ) : RSign :=
  if x < 0 then .neg else if x = 0 then .zero else .pos

def RSign.mul : RSign → RSign → RSign
  | .zero, _ => .zero
  | _, .zero => .zero
  | .pos, s => s
  | .neg, .pos => .neg
  | .neg, .neg => .pos

theorem rsign_eq_zero {x : ℝ} : rsign x = .zero ↔ x = 0 := by
  unfold rsign
  split_ifs with h1 h2
  · exact ⟨False.elim,fun h => (h1.ne h).elim⟩
  · exact ⟨fun _ => h2,fun _ => rfl⟩
  · exact ⟨False.elim,fun h => (h2 h).elim⟩

theorem rsign_eq_pos {x : ℝ} : rsign x = .pos ↔ 0 < x := by
  unfold rsign
  split_ifs with h1 h2
  · exact ⟨False.elim,fun h => by linarith⟩
  · exact ⟨False.elim,fun h => by linarith⟩
  · exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2),fun _ => rfl⟩

theorem rsign_eq_neg {x : ℝ} : rsign x = .neg ↔ x < 0 := by
  unfold rsign
  split_ifs with h1 h2
  · exact ⟨fun _ => h1,fun _ => rfl⟩
  · exact ⟨False.elim,fun h => (h1 h).elim⟩
  · exact ⟨False.elim,fun h => (h1 h).elim⟩

theorem RSign.mul_zero (s : RSign) : s.mul .zero = .zero := by cases s <;> rfl

theorem rsign_mul (a b : ℝ) : rsign (a * b) = (rsign a).mul (rsign b) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [rsign_eq_neg.mpr ha,rsign_eq_neg.mpr hb,rsign_eq_pos.mpr (mul_pos_of_neg_of_neg ha hb)]; rfl
  · rw [mul_zero,rsign_eq_zero.mpr rfl,RSign.mul_zero]
  · rw [rsign_eq_neg.mpr ha,rsign_eq_pos.mpr hb,rsign_eq_neg.mpr (mul_neg_of_neg_of_pos ha hb)]; rfl
  · rw [zero_mul,rsign_eq_zero.mpr rfl,RSign.mul]
  · rw [zero_mul,rsign_eq_zero.mpr rfl,RSign.mul]
  · rw [zero_mul,rsign_eq_zero.mpr rfl,RSign.mul]
  · rw [rsign_eq_pos.mpr ha,rsign_eq_neg.mpr hb,rsign_eq_neg.mpr (mul_neg_of_pos_of_neg ha hb)]; rfl
  · rw [mul_zero,rsign_eq_zero.mpr rfl,RSign.mul_zero]
  · rw [rsign_eq_pos.mpr ha,rsign_eq_pos.mpr hb,rsign_eq_pos.mpr (mul_pos ha hb)]; rfl

theorem rsign_cancel_left {a b c : ℝ} (hc : c ≠ 0) (h : rsign (c * a) = rsign (c * b)) :
    rsign a = rsign b := by
  rw [rsign_mul,rsign_mul] at h
  rcases lt_trichotomy c 0 with hlt | rfl | hgt
  · rw [rsign_eq_neg.mpr hlt] at h
    cases ha : rsign a <;> cases hb : rsign b <;> simp [ha,hb,RSign.mul] at h ⊢
  · exact (hc rfl).elim
  · rw [rsign_eq_pos.mpr hgt] at h
    cases ha : rsign a <;> cases hb : rsign b <;> simp [ha,hb,RSign.mul] at h ⊢

def dedupAdj {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if a = b then dedupAdj (b :: rest) else a :: dedupAdj (b :: rest)

theorem mem_dedupAdj {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    x ∈ dedupAdj xs ↔ x ∈ xs := by
  match xs with
  | [] => simp [dedupAdj]
  | [a] => simp [dedupAdj]
  | a :: b :: rest =>
    simp only [dedupAdj]
    split_ifs with hab
    · subst hab
      rw [mem_dedupAdj]
      simp
    · rw [List.mem_cons,mem_dedupAdj,List.mem_cons]
      simp [List.mem_cons]

theorem dedupAdj_cons_eq {α : Type} [DecidableEq α] (a : α) (xs : List α) :
    dedupAdj (a :: a :: xs) = dedupAdj (a :: xs) := by
  simp [dedupAdj]

theorem dedupAdj_cons_head {α : Type} [DecidableEq α] (y : α) (rest : List α) :
    ∃ tail : List α, dedupAdj (y :: rest) = y :: tail := by
  induction rest generalizing y with
  | nil => exact ⟨[],rfl⟩
  | cons z rest' ih =>
    simp only [dedupAdj]
    split_ifs with hyz
    · subst hyz; exact ih y
    · exact ⟨dedupAdj (z :: rest'),rfl⟩

theorem dedupAdj_idem {α : Type} [DecidableEq α] (xs : List α) :
    dedupAdj (dedupAdj xs) = dedupAdj xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [dedupAdj]
      split_ifs with hab
      · exact ih
      · obtain ⟨tail,htail⟩ := dedupAdj_cons_head b rest'
        rw [htail] at ih ⊢
        simp only [dedupAdj,ite_eq_right hab]
        rw [ih]

theorem dedupAdj_cons_dedup {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    dedupAdj (x :: xs) = dedupAdj (x :: dedupAdj xs) := by
  cases xs with
  | nil => rfl
  | cons y rest =>
    obtain ⟨tail,htail⟩ := dedupAdj_cons_head y rest
    rw [htail]
    simp only [dedupAdj]
    split_ifs with hxy
    · rw [← htail,dedupAdj_idem]
    · rw [← htail,dedupAdj_idem]

theorem dedupAdj_cons_congr {α : Type} [DecidableEq α] (x : α) {l₁ l₂ : List α}
    (h : dedupAdj l₁ = dedupAdj l₂) : dedupAdj (x :: l₁) = dedupAdj (x :: l₂) := by
  rw [dedupAdj_cons_dedup,h,← dedupAdj_cons_dedup]

theorem dedupAdj_idempotent_of_chain {α : Type} [DecidableEq α] :
    ∀ xs : List α, xs.IsChain (· ≠ ·) → dedupAdj xs = xs
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    rw [List.isChain_cons_cons] at h
    simp only [dedupAdj,ite_eq_right h.1]
    rw [dedupAdj_idempotent_of_chain (b :: rest) h.2]

def rootSet (L : List (Polynomial ℝ)) : Finset ℝ :=
  L.foldr (fun p s => (if p = 0 then ∅ else p.roots.toFinset) ∪ s) ∅

theorem mem_rootSet {L : List (Polynomial ℝ)} {r : ℝ} :
    r ∈ rootSet L ↔ ∃ p ∈ L, p ≠ 0 ∧ p.eval r = 0 := by
  induction L with
  | nil => simp [rootSet]
  | cons p rest ih =>
    change r ∈ (if p = 0 then ∅ else p.roots.toFinset) ∪ rootSet rest ↔ _
    rw [Finset.mem_union,ih]
    simp only [List.mem_cons]
    by_cases hp : p = 0
    · simp [hp]
    · simp [hp,Polynomial.mem_roots hp,Polynomial.IsRoot]

def sortedRoots (L : List (Polynomial ℝ)) : List ℝ :=
  (rootSet L).sort (· ≤ ·)

theorem mem_sortedRoots {L : List (Polynomial ℝ)} {r : ℝ} :
    r ∈ sortedRoots L ↔ r ∈ rootSet L :=
  Finset.mem_sort _

theorem sortedRoots_pairwise (L : List (Polynomial ℝ)) :
    (sortedRoots L).Pairwise (· < ·) := by
  have hle := (rootSet L).pairwise_sort (· ≤ ·)
  have hnd := (rootSet L).sort_nodup (· ≤ ·)
  exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2

def midpoints : List ℝ → List ℝ
  | [] => []
  | [r] => [r, r + 1]
  | r₁ :: r₂ :: rest => r₁ :: ((r₁ + r₂) / 2) :: midpoints (r₂ :: rest)

def samples : List ℝ → List ℝ
  | [] => [0]
  | r :: rest => (r - 1) :: midpoints (r :: rest)

theorem midpoints_length (a : ℝ) (l : List ℝ) :
    (midpoints (a :: l)).length = 2 * l.length + 2 := by
  induction l generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [midpoints,List.length_cons,ih b]
    omega

theorem samples_length (rs : List ℝ) : (samples rs).length = 2 * rs.length + 1 := by
  cases rs with
  | nil => rfl
  | cons r rest =>
    simp only [samples,List.length_cons,midpoints_length]
    omega

theorem rsign_const_of_no_root {p : Polynomial ℝ} {a b : ℝ} (hab : a ≤ b)
    (hno : ∀ t ∈ Icc a b, p ≠ 0 → p.eval t ≠ 0) :
    rsign (p.eval a) = rsign (p.eval b) := by
  by_cases hp : p = 0
  · subst hp; simp
  have ha := hno a (left_mem_Icc.mpr hab) hp
  have hb := hno b (right_mem_Icc.mpr hab) hp
  rcases lt_or_gt_of_ne ha with hal | hag <;> rcases lt_or_gt_of_ne hb with hbl | hbg
  · rw [rsign_eq_neg.mpr hal,rsign_eq_neg.mpr hbl]
  · obtain ⟨c,hc,hcz⟩ := intermediate_value_Icc hab p.continuous.continuousOn ⟨hal.le,hbg.le⟩
    exact (hno c hc hp hcz).elim
  · obtain ⟨c,hc,hcz⟩ := intermediate_value_Icc' hab p.continuous.continuousOn ⟨hbl.le,hag.le⟩
    exact (hno c hc hp hcz).elim
  · rw [rsign_eq_pos.mpr hag,rsign_eq_pos.mpr hbg]

theorem rsign_const_between {p : Polynomial ℝ} {a b : ℝ}
    (hno : ∀ t ∈ Icc (min a b) (max a b), p ≠ 0 → p.eval t ≠ 0) :
    rsign (p.eval a) = rsign (p.eval b) := by
  rcases le_total a b with hab | hba
  · exact rsign_const_of_no_root hab (by simpa [min_eq_left hab,max_eq_right hab] using hno)
  · exact (rsign_const_of_no_root hba (by simpa [min_eq_right hba,max_eq_left hba] using hno)).symm

def signVec (L : List (Polynomial ℝ)) (t : ℝ) : List RSign :=
  L.map (fun p => rsign (p.eval t))

theorem signVec_const_of_no_root {L : List (Polynomial ℝ)} {a b : ℝ}
    (hno : ∀ t ∈ Icc (min a b) (max a b), t ∉ rootSet L) :
    signVec L a = signVec L b := by
  unfold signVec
  refine List.map_congr_left fun p hp => rsign_const_between fun t ht hpnz hpe => ?_
  exact hno t ht (mem_rootSet.mpr ⟨p,hp,hpnz,hpe⟩)

def signTable (L : List (Polynomial ℝ)) : List (List RSign) :=
  (samples (sortedRoots L)).map (signVec L)

def signSeq (L : List (Polynomial ℝ)) : List (List RSign) :=
  dedupAdj (signTable L)

theorem mem_samples_signVec_of_real {L : List (Polynomial ℝ)} {rs : List ℝ}
    (hp : rs.Pairwise (· < ·)) (hsub : ∀ r ∈ rootSet L, r ∈ rs) (t : ℝ) :
    ∃ s ∈ samples rs, signVec L t = signVec L s := by
  cases rs with
  | nil =>
    refine ⟨0,by simp [samples],?_⟩
    exact signVec_const_of_no_root fun u _ hu => List.not_mem_nil (hsub u hu)
  | cons r rest =>
    by_cases ht : t < r
    · refine ⟨r - 1,by simp [samples],?_⟩
      apply signVec_const_of_no_root
      intro u hu hur
      have hu_mem := hsub u hur
      have hu_ge : r ≤ u := by
        rcases List.mem_cons.mp hu_mem with rfl | hu'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hp).1 u hu').le
      have hu_lt : u < r := lt_of_le_of_lt hu.2 (max_lt ht (by linarith))
      linarith
    · push Not at ht
      suffices ∀ (a : ℝ) (l : List ℝ), (a :: l).Pairwise (· < ·) →
          (∀ u ∈ rootSet L, a ≤ u → u ∈ a :: l) → a ≤ t →
          ∃ s ∈ midpoints (a :: l), signVec L t = signVec L s by
        obtain ⟨s,hs,heq⟩ := this r rest hp (fun u hu _ => hsub u hu) ht
        exact ⟨s,List.mem_cons_of_mem _ hs,heq⟩
      intro a l
      induction l generalizing a with
      | nil =>
        intro _ hsub' hat
        rcases eq_or_lt_of_le hat with rfl | hgt
        · exact ⟨a,by simp [midpoints],rfl⟩
        · refine ⟨a + 1,by simp [midpoints],?_⟩
          apply signVec_const_of_no_root
          intro u hu hur
          have hu_gt : a < u := lt_of_lt_of_le (lt_min hgt (by linarith)) hu.1
          have hu_eq : u = a := by
            have := hsub' u hur hu_gt.le
            simpa using this
          linarith
      | cons b l' ih =>
        intro hpw hsub' hat
        have hab : a < b := (List.pairwise_cons.mp hpw).1 b (by simp)
        rcases eq_or_lt_of_le hat with rfl | hgt
        · exact ⟨a,by simp [midpoints],rfl⟩
        · by_cases htb : t < b
          · refine ⟨(a + b) / 2,by simp [midpoints],?_⟩
            apply signVec_const_of_no_root
            intro u hu hur
            have hu_gt : a < u := lt_of_lt_of_le (lt_min hgt (by linarith)) hu.1
            have hu_lt : u < b := lt_of_le_of_lt hu.2 (max_lt htb (by linarith))
            have hu_mem := hsub' u hur hu_gt.le
            rcases List.mem_cons.mp hu_mem with rfl | hu'
            · linarith
            · rcases List.mem_cons.mp hu' with rfl | hu''
              · linarith
              · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 u hu''
                linarith
          · push Not at htb
            have hsub'' : ∀ u ∈ rootSet L, b ≤ u → u ∈ b :: l' := by
              intro u hur hbu
              have := hsub' u hur (hab.le.trans hbu)
              rcases List.mem_cons.mp this with rfl | hu'
              · linarith
              · exact hu'
            obtain ⟨s,hs,heq⟩ := ih b (List.pairwise_cons.mp hpw).2 hsub'' htb
            exact ⟨s,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs),heq⟩

theorem mem_signTable_iff {L : List (Polynomial ℝ)} {v : List RSign} :
    v ∈ signTable L ↔ ∃ t : ℝ, signVec L t = v := by
  constructor
  · intro hv
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨s,rfl⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨s,hs,heq⟩ := mem_samples_signVec_of_real (sortedRoots_pairwise L)
      (fun r hr => mem_sortedRoots.mpr hr) t
    rw [heq]
    exact List.mem_map.mpr ⟨s,hs,rfl⟩

theorem mem_signSeq_iff {L : List (Polynomial ℝ)} {v : List RSign} :
    v ∈ signSeq L ↔ ∃ t : ℝ, signVec L t = v :=
  mem_dedupAdj.trans mem_signTable_iff

theorem dedupAdj_samples_insert_nonroot {L : List (Polynomial ℝ)}
    {xs ys : List ℝ} {r : ℝ}
    (hr : r ∉ rootSet L)
    (hp : (xs ++ r :: ys).Pairwise (· < ·))
    (hsub : ∀ u ∈ rootSet L, u ∈ xs ++ r :: ys) :
    dedupAdj ((samples (xs ++ r :: ys)).map (signVec L)) =
      dedupAdj ((samples (xs ++ ys)).map (signVec L)) := by
  have hsub' : ∀ u ∈ rootSet L, u ∈ xs ++ ys := by
    intro u hu
    have h := hsub u hu
    rw [List.mem_append,List.mem_cons] at h
    rw [List.mem_append]
    rcases h with h1 | rfl | h2
    · exact Or.inl h1
    · exact (hr hu).elim
    · exact Or.inr h2
  cases xs with
  | nil =>
    cases ys with
    | nil =>
      simp only [List.nil_append,samples,midpoints,List.map_cons,List.map_nil]
      have h1 : signVec L (r - 1) = signVec L r := signVec_const_of_no_root fun u _ hur =>
        List.not_mem_nil (hsub' u hur)
      have h2 : signVec L r = signVec L (r + 1) := signVec_const_of_no_root fun u _ hur =>
        List.not_mem_nil (hsub' u hur)
      have h3 : signVec L (r + 1) = signVec L 0 := signVec_const_of_no_root fun u _ hur =>
        List.not_mem_nil (hsub' u hur)
      rw [h1,h2,h3,dedupAdj_cons_eq,dedupAdj_cons_eq]
    | cons b ys' =>
      simp only [List.nil_append,samples,midpoints,List.map_cons]
      have hrb : r < b := (List.pairwise_cons.mp hp).1 b (by simp)
      have hle_b : ∀ u ∈ b :: ys', b ≤ u := fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 u hu').le
      have hlt_b : ∀ x y : ℝ, x < b → y < b → signVec L x = signVec L y := fun x y hx hy =>
        signVec_const_of_no_root fun u hu hur => by
          have := hle_b u (hsub' u hur)
          have := lt_of_le_of_lt hu.2 (max_lt hx hy)
          linarith
      have h1 : signVec L (r - 1) = signVec L r := hlt_b _ _ (by linarith) hrb
      have h2 : signVec L r = signVec L ((r + b) / 2) := hlt_b _ _ hrb (by linarith)
      have h3 : signVec L ((r + b) / 2) = signVec L (b - 1) := hlt_b _ _ (by linarith) (by linarith)
      rw [h1,h2,h3,dedupAdj_cons_eq,dedupAdj_cons_eq]
  | cons a xs' =>
    suffices ∀ (p : ℝ) (l : List ℝ), (p :: l ++ r :: ys).Pairwise (· < ·) →
        (∀ u ∈ rootSet L, p ≤ u → u ∈ p :: l ++ ys) →
        dedupAdj ((midpoints (p :: l ++ r :: ys)).map (signVec L)) =
          dedupAdj ((midpoints (p :: l ++ ys)).map (signVec L)) by
      have hmid := this a xs' hp (fun u hu _ => hsub' u hu)
      simp only [List.cons_append,samples,List.map_cons]
      exact dedupAdj_cons_congr _ hmid
    intro p l
    induction l generalizing p with
    | nil =>
      intro hpw hsub''
      cases ys with
      | nil =>
        simp only [List.cons_append,List.nil_append,midpoints,List.map_cons,List.map_nil]
        have hpr : p < r := (List.pairwise_cons.mp hpw).1 r (by simp)
        have hgt_p : ∀ x y : ℝ, p < x → p < y → signVec L x = signVec L y := fun x y hx hy =>
          signVec_const_of_no_root fun u hu hur => by
            have hpu : p < u := lt_of_lt_of_le (lt_min hx hy) hu.1
            have := hsub'' u hur hpu.le
            have hu_eq : u = p := by simpa using this
            linarith
        have h1 : signVec L ((p + r) / 2) = signVec L r := hgt_p _ _ (by linarith) hpr
        have h2 : signVec L r = signVec L (r + 1) := hgt_p _ _ hpr (by linarith)
        have h3 : signVec L (r + 1) = signVec L (p + 1) := hgt_p _ _ (by linarith) (by linarith)
        rw [h1,h2,h3]
        have : ∀ (x y : List RSign), dedupAdj [x, y, y, y] = dedupAdj [x, y] := fun x y => by
          rw [dedupAdj_cons_congr x (dedupAdj_cons_eq y [y]),dedupAdj_cons_congr x (dedupAdj_cons_eq y [])]
        exact this _ _
      | cons b ys' =>
        simp only [List.cons_append,List.nil_append,midpoints,List.map_cons]
        have hpr : p < r := (List.pairwise_cons.mp hpw).1 r (by simp)
        have hrb : r < b := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 b (by simp)
        have hgap : ∀ u ∈ p :: b :: ys', u ≤ p ∨ b ≤ u := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact Or.inl le_rfl
          · rcases List.mem_cons.mp hu' with rfl | hu''
            · exact Or.inr le_rfl
            · have hb_pw := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2
              exact Or.inr ((List.pairwise_cons.mp hb_pw).1 u hu'').le
        have hmid : ∀ x y : ℝ, p < x → x < b → p < y → y < b → signVec L x = signVec L y :=
          fun x y hpx hxb hpy hyb => signVec_const_of_no_root fun u hu hur => by
            have hpu : p < u := lt_of_lt_of_le (lt_min hpx hpy) hu.1
            rcases hgap u (hsub'' u hur hpu.le) with hle | hge
            · linarith
            · linarith [hu.2,max_lt hxb hyb]
        have h1 : signVec L ((p + r) / 2) = signVec L r := hmid _ _ (by linarith) (by linarith) hpr hrb
        have h2 : signVec L r = signVec L ((r + b) / 2) := hmid _ _ hpr hrb (by linarith) (by linarith)
        have h3 : signVec L ((r + b) / 2) = signVec L ((p + b) / 2) :=
          hmid _ _ (by linarith) (by linarith) (by linarith) (by linarith)
        rw [h1,h2,h3]
        have : ∀ (x y : List RSign) (rest : List (List RSign)),
            dedupAdj (x :: y :: y :: y :: rest) = dedupAdj (x :: y :: rest) := fun x y rest => by
          rw [dedupAdj_cons_congr x (dedupAdj_cons_eq y (y :: rest)),
            dedupAdj_cons_congr x (dedupAdj_cons_eq y rest)]
        exact this _ _ _
    | cons q l' ih =>
      intro hpw hsub''
      have hpq : p < q := (List.pairwise_cons.mp hpw).1 q (by simp)
      have hpw' : (q :: l' ++ r :: ys).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hsub''' : ∀ u ∈ rootSet L, q ≤ u → u ∈ q :: l' ++ ys := by
        intro u hur hqu
        have hu := hsub'' u hur (hpq.le.trans hqu)
        rcases List.mem_cons.mp hu with rfl | hu'
        · linarith
        · exact hu'
      simp only [List.cons_append,midpoints,List.map_cons]
      exact dedupAdj_cons_congr _ (dedupAdj_cons_congr _ (ih q hpw' hsub'''))

theorem list_eq_of_pairwise_same_mem {l₁ l₂ : List ℝ}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact (List.not_mem_nil ((hm b).mpr (by simp))).elim
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact (List.not_mem_nil ((hm a).mp (by simp))).elim
    | cons b t₂ =>
      have hab : a = b := by
        have ha : a ∈ b :: t₂ := (hm a).mp (by simp)
        have hb : b ∈ a :: t₁ := (hm b).mpr (by simp)
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · have hlt1 : b < a := (List.pairwise_cons.mp h2).1 a ha'
            have hlt2 : a < b := (List.pairwise_cons.mp h1).1 b hb'
            linarith
      subst hab
      congr 1
      apply ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
      intro x
      have hx := hm x
      simp only [List.mem_cons] at hx
      constructor
      · intro h
        have hxa : x ≠ a := ((List.pairwise_cons.mp h1).1 x h).ne'
        exact (hx.mp (Or.inr h)).resolve_left hxa
      · intro h
        have hxa : x ≠ a := ((List.pairwise_cons.mp h2).1 x h).ne'
        exact (hx.mpr (Or.inr h)).resolve_left hxa

theorem dedupAdj_samples_eq {L : List (Polynomial ℝ)} {rs : List ℝ}
    (hp : rs.Pairwise (· < ·)) (hsub : ∀ r ∈ rootSet L, r ∈ rs) :
    dedupAdj ((samples rs).map (signVec L)) = signSeq L := by
  have hgen : ∀ n : ℕ, ∀ rs : List ℝ, rs.length = n →
      rs.Pairwise (· < ·) → (∀ r ∈ rootSet L, r ∈ rs) →
      dedupAdj ((samples rs).map (signVec L)) = signSeq L := by
    intro n
    induction n with
    | zero =>
      intro rs hlen hp' hsub'
      have hrs : rs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hrs
      have heq : sortedRoots L = [] := list_eq_of_pairwise_same_mem (sortedRoots_pairwise L)
        List.Pairwise.nil fun x => by
          rw [mem_sortedRoots]
          exact ⟨fun hx => hsub' x hx,fun hx => (List.not_mem_nil hx).elim⟩
      simp [signSeq,signTable,heq]
    | succ n ih =>
      intro rs hlen hp' hsub'
      by_cases hex : ∃ r ∈ rs, r ∉ rootSet L
      · obtain ⟨r,hr_mem,hr_not⟩ := hex
        obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hr_mem
        rw [dedupAdj_samples_insert_nonroot hr_not hp' hsub']
        have hlen' : (xs ++ ys).length = n := by
          simp only [List.length_append,List.length_cons] at hlen ⊢
          omega
        have hp'' : (xs ++ ys).Pairwise (· < ·) := by
          have hsublist : (xs ++ ys).Sublist (xs ++ r :: ys) :=
            List.Sublist.append_left (List.sublist_cons_self r ys) xs
          exact hp'.sublist hsublist
        have hsub'' : ∀ u ∈ rootSet L, u ∈ xs ++ ys := by
          intro u hu
          have h := hsub' u hu
          rw [List.mem_append,List.mem_cons] at h
          rw [List.mem_append]
          rcases h with h1 | rfl | h2
          · exact Or.inl h1
          · exact (hr_not hu).elim
          · exact Or.inr h2
        exact ih (xs ++ ys) hlen' hp'' hsub''
      · push Not at hex
        have heq : rs = sortedRoots L :=
          list_eq_of_pairwise_same_mem hp' (sortedRoots_pairwise L) fun x => by
            rw [mem_sortedRoots]
            exact ⟨hex x,hsub' x⟩
        rw [heq]
        rfl
  exact hgen rs.length rs rfl hp hsub

theorem samples_pairwise {rs : List ℝ} (hp : rs.Pairwise (· < ·)) :
    (samples rs).Pairwise (· < ·) := by
  cases rs with
  | nil => simp [samples]
  | cons r rest =>
    have hmid : ∀ (a : ℝ) (l : List ℝ), (a :: l).Pairwise (· < ·) →
        (midpoints (a :: l)).Pairwise (· < ·) ∧ ∀ x ∈ midpoints (a :: l), a ≤ x := by
      intro a l
      induction l generalizing a with
      | nil =>
        intro _
        refine ⟨by simp [midpoints],fun x hx => ?_⟩
        simp only [midpoints,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl <;> linarith
      | cons b rest' ih =>
        intro hpw
        have hab : a < b := (List.pairwise_cons.mp hpw).1 b (by simp)
        obtain ⟨hpw',hge⟩ := ih b (List.pairwise_cons.mp hpw).2
        refine ⟨?_,?_⟩
        · simp only [midpoints,List.pairwise_cons]
          refine ⟨fun x hx => ?_,fun x hx => ?_,hpw'⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · linarith
            · linarith [hge x hx']
          · linarith [hge x hx]
        · intro x hx
          simp only [midpoints,List.mem_cons] at hx
          rcases hx with rfl | rfl | hx'
          · exact le_rfl
          · linarith
          · linarith [hge x hx']
    obtain ⟨hpw',hge⟩ := hmid r rest hp
    simp only [samples,List.pairwise_cons]
    exact ⟨fun x hx => by linarith [hge x hx],hpw'⟩

theorem samples_even_not_mem {rs : List ℝ} (hp : rs.Pairwise (· < ·)) :
    ∀ k (hk : 2 * k < (samples rs).length), (samples rs)[2 * k] ∉ rs := by
  cases rs with
  | nil => intro k hk; simp
  | cons r rest =>
    have hmid : ∀ (a : ℝ) (l : List ℝ), (a :: l).Pairwise (· < ·) →
        (∀ i (hi : 2 * i < (midpoints (a :: l)).length),
          (midpoints (a :: l))[2 * i] = (a :: l)[i]'(by rw [midpoints_length] at hi; simp; omega)) ∧
        (∀ i (hi : 2 * i + 1 < (midpoints (a :: l)).length),
          (midpoints (a :: l))[2 * i + 1] ∉ a :: l) := by
      intro a l
      induction l generalizing a with
      | nil =>
        intro _
        refine ⟨fun i hi => ?_,fun i hi => ?_⟩
        · have : i = 0 := by simp [midpoints] at hi; omega
          subst i; rfl
        · have : i = 0 := by simp [midpoints] at hi; omega
          subst i
          simp [midpoints]
      | cons b rest' ih =>
        intro hpw
        have hab : a < b := (List.pairwise_cons.mp hpw).1 b (by simp)
        obtain ⟨heven,hodd⟩ := ih b (List.pairwise_cons.mp hpw).2
        refine ⟨fun i hi => ?_,fun i hi => ?_⟩
        · cases i with
          | zero => rfl
          | succ i' =>
            simpa [midpoints,show 2 * (i' + 1) = 2 * i' + 2 by omega] using
              heven i' (by simp [midpoints] at hi; omega)
        · cases i with
          | zero =>
            simp only [midpoints,mul_zero,zero_add,List.getElem_cons_succ,List.getElem_cons_zero,
              List.mem_cons,not_or]
            refine ⟨by linarith,by linarith,fun hmem => ?_⟩
            have hlt := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 _ hmem
            linarith
          | succ i' =>
            have hmem := hodd i' (by simp [midpoints] at hi; omega)
            have hval : (midpoints (a :: b :: rest'))[2 * (i' + 1) + 1] =
                (midpoints (b :: rest'))[2 * i' + 1]'(by simp [midpoints] at hi; omega) := by
              simp [midpoints,show 2 * (i' + 1) + 1 = (2 * i' + 1) + 2 by omega]
            rw [hval]
            intro h
            rcases List.mem_cons.mp h with heq | h'
            · have hge : b ≤ (midpoints (b :: rest'))[2 * i' + 1]'(by simp [midpoints] at hi; omega) := by
                have h0 : (midpoints (b :: rest'))[0]'(by simp [midpoints_length]) = b := by
                  cases rest' <;> rfl
                have hpw_m := (samples_pairwise (List.pairwise_cons.mp hpw).2)
                have hpw_m' : (midpoints (b :: rest')).Pairwise (· < ·) :=
                  (List.pairwise_cons.mp hpw_m).2
                have hlt := List.pairwise_iff_getElem.mp hpw_m' 0 (2 * i' + 1)
                  (by simp [midpoints_length]) (by simp [midpoints] at hi; omega) (by omega)
                rw [h0] at hlt
                exact hlt.le
              linarith
            · exact hmem h'
    obtain ⟨_,hodd⟩ := hmid r rest hp
    intro k hk
    cases k with
    | zero =>
      simp only [samples,mul_zero,List.getElem_cons_zero,List.mem_cons,not_or]
      refine ⟨by linarith,fun hmem => ?_⟩
      have := (List.pairwise_cons.mp hp).1 _ hmem
      linarith
    | succ k' =>
      have hval : (samples (r :: rest))[2 * (k' + 1)] =
          (midpoints (r :: rest))[2 * k' + 1]'(by simp [samples] at hk; omega) := by
        simp [samples,show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega]
      rw [hval]
      exact hodd k' (by simp [samples] at hk; omega)

theorem samples_odd_eq {rs : List ℝ} (k : ℕ) (hk : k < rs.length) :
    (samples rs)[2 * k + 1]'(by rw [samples_length]; omega) = rs[k] := by
  cases rs with
  | nil => simp at hk
  | cons r rest =>
    have hmid : ∀ (a : ℝ) (l : List ℝ) (i : ℕ) (hi : i < (a :: l).length),
        (midpoints (a :: l))[2 * i]'(by rw [midpoints_length]; simp at hi; omega) = (a :: l)[i] := by
      intro a l
      induction l generalizing a with
      | nil =>
        intro i hi
        have : i = 0 := by simp at hi; omega
        subst i; rfl
      | cons b rest' ih =>
        intro i hi
        cases i with
        | zero => rfl
        | succ i' =>
          simpa [midpoints,show 2 * (i' + 1) = 2 * i' + 2 by omega] using
            ih b i' (by simp at hi ⊢; omega)
    simpa [samples] using hmid r rest k hk

theorem signTable_chain_ne (L : List (Polynomial ℝ)) :
    (signTable L).IsChain (· ≠ ·) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hlen : (signTable L).length = 2 * (sortedRoots L).length + 1 := by
    simp [signTable,samples_length]
  rw [hlen] at hi
  simp only [signTable,List.getElem_map]
  rcases Nat.even_or_odd' i with ⟨k,rfl | rfl⟩
  · have hk : k < (sortedRoots L).length := by omega
    have hr_mem : (sortedRoots L)[k] ∈ rootSet L :=
      mem_sortedRoots.mp (List.getElem_mem hk)
    obtain ⟨p,hpL,hpnz,hpe⟩ := mem_rootSet.mp hr_mem
    have hnot : (samples (sortedRoots L))[2 * k]'(by rw [samples_length]; omega) ∉ sortedRoots L :=
      samples_even_not_mem (sortedRoots_pairwise L) k (by rw [samples_length]; omega)
    have hpe2 : p.eval ((samples (sortedRoots L))[2 * k]'(by rw [samples_length]; omega)) ≠ 0 := by
      intro h0
      exact hnot (mem_sortedRoots.mpr (mem_rootSet.mpr ⟨p,hpL,hpnz,h0⟩))
    intro heq
    obtain ⟨idx,hidx,rfl⟩ := List.getElem_of_mem hpL
    have hidx_eq := congrArg (fun l : List RSign => l[idx]?) heq
    simp only [signVec,List.getElem?_map,List.getElem?_eq_getElem hidx,Option.map_some,
      Option.some.injEq] at hidx_eq
    rw [samples_odd_eq k hk,hpe,rsign_eq_zero.mpr rfl] at hidx_eq
    exact hpe2 (rsign_eq_zero.mp hidx_eq)
  · have hk : k < (sortedRoots L).length := by omega
    have hr_mem : (sortedRoots L)[k] ∈ rootSet L :=
      mem_sortedRoots.mp (List.getElem_mem hk)
    obtain ⟨p,hpL,hpnz,hpe⟩ := mem_rootSet.mp hr_mem
    have hnot : (samples (sortedRoots L))[2 * (k + 1)]'(by rw [samples_length]; omega) ∉ sortedRoots L :=
      samples_even_not_mem (sortedRoots_pairwise L) (k + 1) (by rw [samples_length]; omega)
    have hpe2 : p.eval ((samples (sortedRoots L))[2 * (k + 1)]'(by rw [samples_length]; omega)) ≠ 0 := by
      intro h0
      exact hnot (mem_sortedRoots.mpr (mem_rootSet.mpr ⟨p,hpL,hpnz,h0⟩))
    intro heq
    obtain ⟨idx,hidx,rfl⟩ := List.getElem_of_mem hpL
    have hidx_eq := congrArg (fun l : List RSign => l[idx]?) heq
    simp only [signVec,List.getElem?_map,List.getElem?_eq_getElem hidx,Option.map_some,
      Option.some.injEq] at hidx_eq
    have he2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [samples_odd_eq k hk,hpe,rsign_eq_zero.mpr rfl] at hidx_eq
    simp only [he2] at hidx_eq
    exact hpe2 (rsign_eq_zero.mp hidx_eq.symm)

theorem signSeq_eq_signTable (L : List (Polynomial ℝ)) :
    signSeq L = signTable L :=
  dedupAdj_idempotent_of_chain (signTable L) (signTable_chain_ne L)

end RealQE
end Weyl
