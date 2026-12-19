module

public import TwoTermWeylLawLean.SignTable

@[expose] public section
noncomputable section

open Set Filter Polynomial

namespace Weyl
namespace RealQE

def signAtInf (p : Polynomial ℝ) (pos : Bool) : RSign :=
  if pos || Even p.natDegree then rsign p.leadingCoeff
  else RSign.neg.mul (rsign p.leadingCoeff)

theorem signAtInf_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0) (pos : Bool) :
    signAtInf p pos ≠ .zero := by
  have hlc : rsign p.leadingCoeff ≠ .zero := fun h =>
    (Polynomial.leadingCoeff_ne_zero.mpr hp) (rsign_eq_zero.mp h)
  unfold signAtInf
  split_ifs
  · exact hlc
  · cases h : rsign p.leadingCoeff
    · simp [RSign.mul]
    · exact (hlc h).elim
    · simp [RSign.mul]

theorem eval_eq_leading_add_lower (p : Polynomial ℝ) (t : ℝ) :
    p.eval t = p.leadingCoeff * t ^ p.natDegree +
      ∑ k ∈ Finset.range p.natDegree, p.coeff k * t ^ k := by
  rw [Polynomial.eval_eq_sum_range,Finset.sum_range_succ,add_comm,Polynomial.coeff_natDegree]

theorem exists_sign_atTop {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ M : ℝ, ∀ t ≥ M, rsign (p.eval t) = signAtInf p true := by
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  simp only [signAtInf,Bool.true_or,ite_true]
  by_cases hd : p.natDegree = 0
  · refine ⟨0,fun t _ => ?_⟩
    rw [eval_eq_leading_add_lower,hd,pow_zero,mul_one,Finset.range_zero,Finset.sum_empty,add_zero]
  · let S : ℝ := ∑ k ∈ Finset.range p.natDegree, |p.coeff k|
    let M : ℝ := max 1 (2 * S / |p.leadingCoeff| + 1)
    refine ⟨M,fun t ht => ?_⟩
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have htpos : 0 < t := by linarith
    have hlow : |∑ k ∈ Finset.range p.natDegree, p.coeff k * t ^ k| ≤
        S * t ^ (p.natDegree - 1) := by
      calc
        |∑ k ∈ Finset.range p.natDegree, p.coeff k * t ^ k|
            ≤ ∑ k ∈ Finset.range p.natDegree, |p.coeff k * t ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range p.natDegree, |p.coeff k| * t ^ (p.natDegree - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul,abs_pow,abs_of_pos htpos]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ ht1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) (abs_nonneg _)
        _ = S * t ^ (p.natDegree - 1) := (Finset.sum_mul _ _ _).symm
    have hpow : t ^ p.natDegree = t * t ^ (p.natDegree - 1) := by
      rw [← pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)]
    have hdom : S * t ^ (p.natDegree - 1) < |p.leadingCoeff| * t ^ p.natDegree := by
      have hM : 2 * S / |p.leadingCoeff| < t := by
        have := (le_max_right 1 (2 * S / |p.leadingCoeff| + 1)).trans ht
        linarith
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hlc_pos : 0 < |p.leadingCoeff| := abs_pos.mpr hlc
      have h1 : S < |p.leadingCoeff| * t := by
        have h2 := (div_lt_iff₀ hlc_pos).mp hM
        linarith
      rw [hpow,← mul_assoc]
      exact mul_lt_mul_of_pos_right h1 (pow_pos htpos _)
    have hlt : |∑ k ∈ Finset.range p.natDegree, p.coeff k * t ^ k| <
        |p.leadingCoeff| * t ^ p.natDegree := lt_of_le_of_lt hlow hdom
    rw [eval_eq_leading_add_lower]
    rcases lt_or_gt_of_ne hlc with hneg | hpos
    · rw [abs_of_neg hneg] at hlt
      have hsum_neg : p.leadingCoeff * t ^ p.natDegree +
          ∑ k ∈ Finset.range p.natDegree, p.coeff k * t ^ k < 0 := by
        linarith [(abs_lt.mp hlt).2]
      rw [rsign_eq_neg.mpr hsum_neg,rsign_eq_neg.mpr hneg]
    · rw [abs_of_pos hpos] at hlt
      have hsum_pos : 0 < p.leadingCoeff * t ^ p.natDegree +
          ∑ k ∈ Finset.range p.natDegree, p.coeff k * t ^ k := by
        linarith [(abs_lt.mp hlt).1]
      rw [rsign_eq_pos.mpr hsum_pos,rsign_eq_pos.mpr hpos]

theorem exists_sign_atBot {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ M : ℝ, ∀ t ≤ M, rsign (p.eval t) = signAtInf p false := by
  let q : Polynomial ℝ := p.comp (-Polynomial.X)
  have hq_eval : ∀ t : ℝ, q.eval t = p.eval (-t) := fun t => by simp [q]
  have hq_ne : q ≠ 0 := by
    intro h0
    apply hp
    exact Polynomial.funext fun t => by
      have := hq_eval (-t)
      rw [h0,Polynomial.eval_zero,neg_neg] at this
      rw [← this,Polynomial.eval_zero]
  have hq_lc : q.leadingCoeff = (-1) ^ p.natDegree * p.leadingCoeff := by
    have h1 := Polynomial.leadingCoeff_comp (p := p) (q := -Polynomial.X) (by simp)
    simp only [q,Polynomial.leadingCoeff_neg,Polynomial.leadingCoeff_X,mul_comm] at h1 ⊢
    exact h1
  obtain ⟨M,hM⟩ := exists_sign_atTop hq_ne
  refine ⟨-M,fun t ht => ?_⟩
  have h1 := hM (-t) (by linarith)
  rw [hq_eval,neg_neg] at h1
  rw [h1]
  simp only [signAtInf,Bool.true_or,Bool.false_or,ite_true,hq_lc,rsign_mul]
  by_cases he : Even p.natDegree
  · simp only [he,decide_true,ite_true,he.neg_one_pow,rsign_eq_pos.mpr one_pos]
    cases rsign p.leadingCoeff <;> rfl
  · simp [he,(Nat.not_even_iff_odd.mp he).neg_one_pow,rsign_eq_neg.mpr (by norm_num : (-1 : ℝ) < 0)]

theorem deriv_ne_zero_of_pos_deg {p : Polynomial ℝ} (hd : 1 ≤ p.natDegree) :
    derivative p ≠ 0 := by
  intro h0
  have hc := congrArg (fun q : Polynomial ℝ => q.coeff (p.natDegree - 1)) h0
  rw [Polynomial.coeff_derivative,Nat.sub_add_cancel hd,Polynomial.coeff_natDegree,
    Polynomial.coeff_zero] at hc
  have hp : p ≠ 0 := fun hp0 => by rw [hp0,Polynomial.natDegree_zero] at hd; omega
  rcases mul_eq_zero.mp hc with h1 | h2
  · exact Polynomial.leadingCoeff_ne_zero.mpr hp h1
  · have hpos : (0 : ℝ) < ((p.natDegree - 1 : ℕ) : ℝ) + 1 := by positivity
    linarith

theorem no_interior_root_of_same_or_zero {p : Polynomial ℝ} {a b : ℝ}
    (hder : ∀ t ∈ Ioo a b, (derivative p).eval t ≠ 0)
    (hnot_opp : ¬ (p.eval a < 0 ∧ 0 < p.eval b) ∧ ¬ (0 < p.eval a ∧ p.eval b < 0)) :
    ∀ t ∈ Ioo a b, p.eval t ≠ 0 := by
  intro t ht hpt
  by_cases ha : p.eval a = 0
  · obtain ⟨c,hc,hcz⟩ := exists_deriv_eq_zero ht.1 p.continuous.continuousOn (ha.trans hpt.symm)
    rw [(p.hasDerivAt c).deriv] at hcz
    exact hder c ⟨hc.1,hc.2.trans ht.2⟩ hcz
  by_cases hb : p.eval b = 0
  · obtain ⟨c,hc,hcz⟩ := exists_deriv_eq_zero ht.2 p.continuous.continuousOn (hpt.trans hb.symm)
    rw [(p.hasDerivAt c).deriv] at hcz
    exact hder c ⟨ht.1.trans hc.1,hc.2⟩ hcz
  obtain ⟨c₁,hc₁,hslope₁⟩ := exists_deriv_eq_slope (fun u => p.eval u) ht.1 p.continuous.continuousOn
    (fun x _ => (p.hasDerivAt x).differentiableAt.differentiableWithinAt)
  obtain ⟨c₂,hc₂,hslope₂⟩ := exists_deriv_eq_slope (fun u => p.eval u) ht.2 p.continuous.continuousOn
    (fun x _ => (p.hasDerivAt x).differentiableAt.differentiableWithinAt)
  rw [(p.hasDerivAt c₁).deriv,hpt,zero_sub] at hslope₁
  rw [(p.hasDerivAt c₂).deriv,hpt,sub_zero] at hslope₂
  have hc1_mem : c₁ ∈ Ioo a b := ⟨hc₁.1,hc₁.2.trans ht.2⟩
  have hc2_mem : c₂ ∈ Ioo a b := ⟨ht.1.trans hc₂.1,hc₂.2⟩
  have hc12 : c₁ < c₂ := hc₁.2.trans hc₂.1
  rcases lt_or_gt_of_ne ha with hal | hag <;> rcases lt_or_gt_of_ne hb with hbl | hbg
  · have hpos1 : 0 < (derivative p).eval c₁ := by
      rw [hslope₁]; exact div_pos (neg_pos.mpr hal) (sub_pos.mpr ht.1)
    have hneg2 : (derivative p).eval c₂ < 0 := by
      rw [hslope₂]; exact div_neg_of_neg_of_pos hbl (sub_pos.mpr ht.2)
    obtain ⟨c,hc,hcz⟩ := intermediate_value_Icc' hc12.le (derivative p).continuous.continuousOn
      ⟨hneg2.le,hpos1.le⟩
    exact hder c ⟨hc1_mem.1.trans_le hc.1,hc.2.trans_lt hc2_mem.2⟩ hcz
  · exact hnot_opp.1 ⟨hal,hbg⟩
  · exact hnot_opp.2 ⟨hag,hbl⟩
  · have hneg1 : (derivative p).eval c₁ < 0 := by
      rw [hslope₁]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hag) (sub_pos.mpr ht.1)
    have hpos2 : 0 < (derivative p).eval c₂ := by
      rw [hslope₂]; exact div_pos hbg (sub_pos.mpr ht.2)
    obtain ⟨c,hc,hcz⟩ := intermediate_value_Icc hc12.le (derivative p).continuous.continuousOn
      ⟨hneg1.le,hpos2.le⟩
    exact hder c ⟨hc1_mem.1.trans_le hc.1,hc.2.trans_lt hc2_mem.2⟩ hcz

theorem unique_interior_root_of_opp {p : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hder : ∀ t ∈ Ioo a b, (derivative p).eval t ≠ 0)
    (hopp : (p.eval a < 0 ∧ 0 < p.eval b) ∨ (0 < p.eval a ∧ p.eval b < 0)) :
    ∃! u : ℝ, u ∈ Ioo a b ∧ p.eval u = 0 := by
  have hex : ∃ u ∈ Ioo a b, p.eval u = 0 := by
    rcases hopp with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · obtain ⟨u,hu,huz⟩ := intermediate_value_Icc hab.le p.continuous.continuousOn ⟨ha.le,hb.le⟩
      refine ⟨u,⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩,huz⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    · obtain ⟨u,hu,huz⟩ := intermediate_value_Icc' hab.le p.continuous.continuousOn ⟨hb.le,ha.le⟩
      refine ⟨u,⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩,huz⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
  obtain ⟨u,hu,huz⟩ := hex
  refine ⟨u,⟨hu,huz⟩,fun v ⟨hv,hvz⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c,hc,hcz⟩ := exists_deriv_eq_zero hlt p.continuous.continuousOn (hvz.trans huz.symm)
    rw [(p.hasDerivAt c).deriv] at hcz
    exact hder c ⟨hv.1.trans hc.1,hc.2.trans hu.2⟩ hcz
  · obtain ⟨c,hc,hcz⟩ := exists_deriv_eq_zero hgt p.continuous.continuousOn (huz.trans hvz.symm)
    rw [(p.hasDerivAt c).deriv] at hcz
    exact hder c ⟨hu.1.trans hc.1,hc.2.trans hv.2⟩ hcz

def intervalSeq (sL sR : RSign) (vL : List RSign) : List (List RSign) :=
  match sL, sR with
  | .neg, .pos => [.neg :: vL, .zero :: vL, .pos :: vL]
  | .pos, .neg => [.pos :: vL, .zero :: vL, .neg :: vL]
  | .zero, s => [s :: vL]
  | s, _ => [s :: vL]

def liftAux (sTop : RSign) : RSign → List RSign → List (List RSign) → List (List RSign)
  | sL, [], [v] => intervalSeq sL sTop v
  | sL, r :: rs, v :: w :: rest =>
    intervalSeq sL r v ++ (r :: w) :: liftAux sTop r rs rest
  | _, _, _ => []

def liftSignSeq (sBot sTop : RSign) (pRoots : List RSign) (LTable : List (List RSign)) :
    List (List RSign) :=
  dedupAdj (liftAux sTop sBot pRoots LTable)

def midChain : ℝ → List ℝ → ℝ → List ℝ
  | a, [], b => [(a + b) / 2]
  | a, r :: rest, b => ((a + r) / 2) :: r :: midChain r rest b

theorem midpoints_eq_midChain (a : ℝ) (S : List ℝ) (b : ℝ) :
    midpoints (a :: (S ++ [b])) = a :: midChain a S b ++ [b, b + 1] := by
  induction S generalizing a with
  | nil => simp [midpoints,midChain]
  | cons r rest ih =>
    simp only [List.cons_append,midpoints,midChain,ih r]

theorem midChain_append (a : ℝ) (S₁ : List ℝ) (r : ℝ) (S₂ : List ℝ) (b : ℝ) :
    midChain a (S₁ ++ r :: S₂) b = midChain a S₁ r ++ r :: midChain r S₂ b := by
  induction S₁ generalizing a with
  | nil => rfl
  | cons u rest ih =>
    simp only [List.cons_append,midChain,ih u]

theorem dedupAdj_append_same_end {α : Type} [DecidableEq α] (xs : List α) (a : α) :
    dedupAdj (xs ++ [a, a]) = dedupAdj (xs ++ [a]) := by
  induction xs with
  | nil => simp [dedupAdj]
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append,List.nil_append,dedupAdj]
      split_ifs with hxa
      · subst hxa; rfl
      · rfl
    | cons y rest' =>
      simp only [List.cons_append,dedupAdj]
      split_ifs with hxy
      · exact ih
      · congr 1

theorem rsign_interior_of_no_root {p : Polynomial ℝ} {a b t : ℝ}
    (ht : t ∈ Ioo a b)
    (hno : ∀ u ∈ Ioo a b, p.eval u ≠ 0)
    (hne : rsign (p.eval a) ≠ .zero ∨ rsign (p.eval b) ≠ .zero) :
    rsign (p.eval t) = if rsign (p.eval a) = .zero then rsign (p.eval b) else rsign (p.eval a) := by
  by_cases ha : rsign (p.eval a) = .zero
  · rw [ite_eq_left ha]
    have hb : rsign (p.eval b) ≠ .zero := hne.resolve_left (not_not.mpr ha)
    exact rsign_const_of_no_root ht.2.le fun u hu _ => by
      rcases eq_or_lt_of_le hu.2 with rfl | hub
      · exact fun h => hb (rsign_eq_zero.mpr h)
      · exact hno u ⟨ht.1.trans_le hu.1,hub⟩
  · rw [ite_eq_right ha]
    exact (rsign_const_of_no_root ht.1.le fun u hu _ => by
      rcases eq_or_lt_of_le hu.1 with rfl | hau
      · exact fun h => ha (rsign_eq_zero.mpr h)
      · exact hno u ⟨hau,hu.2.trans_lt ht.2⟩).symm

theorem interval_midChain_eq {p : Polynomial ℝ} {L : List (Polynomial ℝ)} {a b : ℝ}
    (hab : a < b) (hdeg : 1 ≤ p.natDegree)
    (hno : ∀ u ∈ Ioo a b, u ∉ rootSet (derivative p :: L))
    (hs : List ℝ) (hpw : hs.Pairwise (· < ·))
    (hmem : ∀ u, u ∈ hs ↔ u ∈ Ioo a b ∧ p.eval u = 0)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    (midChain a hs b).map (signVec (p :: L)) =
      intervalSeq (rsign (p.eval a)) (rsign (p.eval b)) (signVec L x) := by
  have hp : p ≠ 0 := fun h0 => by rw [h0,Polynomial.natDegree_zero] at hdeg; omega
  have hder_ne : derivative p ≠ 0 := deriv_ne_zero_of_pos_deg hdeg
  have hder : ∀ u ∈ Ioo a b, (derivative p).eval u ≠ 0 := fun u hu h0 =>
    hno u hu (mem_rootSet.mpr ⟨derivative p,by simp,hder_ne,h0⟩)
  have hL_const : ∀ t ∈ Ioo a b, signVec L t = signVec L x := fun t ht =>
    signVec_const_of_no_root fun u hu hur => by
      have hu_mem : u ∈ Ioo a b := ⟨lt_of_lt_of_le (lt_min ht.1 hx.1) hu.1,
        lt_of_le_of_lt hu.2 (max_lt ht.2 hx.2)⟩
      obtain ⟨q,hqL,hqnz,hqe⟩ := mem_rootSet.mp hur
      exact hno u hu_mem (mem_rootSet.mpr ⟨q,List.mem_cons_of_mem _ hqL,hqnz,hqe⟩)
  have hnot_both_zero : rsign (p.eval a) ≠ .zero ∨ rsign (p.eval b) ≠ .zero := by
    by_contra hboth
    push Not at hboth
    have ha0 := rsign_eq_zero.mp hboth.1
    have hb0 := rsign_eq_zero.mp hboth.2
    obtain ⟨c,hc,hcz⟩ := exists_deriv_eq_zero hab p.continuous.continuousOn (ha0.trans hb0.symm)
    rw [(p.hasDerivAt c).deriv] at hcz
    exact hder c hc hcz
  by_cases hopp : (p.eval a < 0 ∧ 0 < p.eval b) ∨ (0 < p.eval a ∧ p.eval b < 0)
  · obtain ⟨u,⟨hu,huz⟩,huniq⟩ := unique_interior_root_of_opp hab hder hopp
    have hhs : hs = [u] := list_eq_of_pairwise_same_mem hpw (List.pairwise_singleton _ _) fun y => by
      rw [hmem y,List.mem_singleton]
      exact ⟨fun hy => huniq y hy,fun hy => hy ▸ ⟨hu,huz⟩⟩
    rw [hhs]
    simp only [midChain,List.map_cons,List.map_nil]
    have hno_left : ∀ t ∈ Ioo a u, p.eval t ≠ 0 := fun t ht htz =>
      (ht.2.ne (huniq t ⟨⟨ht.1,ht.2.trans hu.2⟩,htz⟩)).elim
    have hno_right : ∀ t ∈ Ioo u b, p.eval t ≠ 0 := fun t ht htz =>
      (ht.1.ne' (huniq t ⟨⟨hu.1.trans ht.1,ht.2⟩,htz⟩)).elim
    have hmid1 : (a + u) / 2 ∈ Ioo a u := ⟨by linarith [hu.1],by linarith [hu.1]⟩
    have hmid2 : (u + b) / 2 ∈ Ioo u b := ⟨by linarith [hu.2],by linarith [hu.2]⟩
    have hL1 := hL_const ((a + u) / 2) ⟨hmid1.1,hmid1.2.trans hu.2⟩
    have hLu := hL_const u hu
    have hL2 := hL_const ((u + b) / 2) ⟨hu.1.trans hmid2.1,hmid2.2⟩
    rcases hopp with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have hsa := rsign_eq_neg.mpr ha
      have hsb := rsign_eq_pos.mpr hb
      have hsu : rsign (p.eval u) = .zero := rsign_eq_zero.mpr huz
      have hs1 : rsign (p.eval ((a + u) / 2)) = .neg := by
        have := rsign_interior_of_no_root hmid1 hno_left (Or.inl (by rw [hsa]; simp))
        simpa [hsa] using this
      have hs2 : rsign (p.eval ((u + b) / 2)) = .pos := by
        have := rsign_interior_of_no_root hmid2 hno_right (Or.inr (by rw [hsb]; simp))
        simpa [hsu,hsb] using this
      change [rsign (p.eval ((a + u) / 2)) :: signVec L ((a + u) / 2),
        rsign (p.eval u) :: signVec L u,
        rsign (p.eval ((u + b) / 2)) :: signVec L ((u + b) / 2)] = _
      simp [intervalSeq,hsa,hsb,hs1,hsu,hs2,hL1,hLu,hL2]
    · have hsa := rsign_eq_pos.mpr ha
      have hsb := rsign_eq_neg.mpr hb
      have hsu : rsign (p.eval u) = .zero := rsign_eq_zero.mpr huz
      have hs1 : rsign (p.eval ((a + u) / 2)) = .pos := by
        have := rsign_interior_of_no_root hmid1 hno_left (Or.inl (by rw [hsa]; simp))
        simpa [hsa] using this
      have hs2 : rsign (p.eval ((u + b) / 2)) = .neg := by
        have := rsign_interior_of_no_root hmid2 hno_right (Or.inr (by rw [hsb]; simp))
        simpa [hsu,hsb] using this
      change [rsign (p.eval ((a + u) / 2)) :: signVec L ((a + u) / 2),
        rsign (p.eval u) :: signVec L u,
        rsign (p.eval ((u + b) / 2)) :: signVec L ((u + b) / 2)] = _
      simp [intervalSeq,hsa,hsb,hs1,hsu,hs2,hL1,hLu,hL2]
  · push Not at hopp
    have hno_p : ∀ u ∈ Ioo a b, p.eval u ≠ 0 := no_interior_root_of_same_or_zero hder
      ⟨fun ⟨h1,h2⟩ => (hopp.1 h1).not_gt h2,fun ⟨h1,h2⟩ => (hopp.2 h1).not_gt h2⟩
    have hhs : hs = [] := by
      cases hs with
      | nil => rfl
      | cons u _ =>
        have hu := (hmem u).mp (by simp)
        exact (hno_p u hu.1 hu.2).elim
    rw [hhs]
    simp only [midChain,List.map_cons,List.map_nil]
    have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith,by linarith⟩
    have hLm := hL_const ((a + b) / 2) hmid
    have hsp := rsign_interior_of_no_root hmid hno_p hnot_both_zero
    have hmatch : intervalSeq (rsign (p.eval a)) (rsign (p.eval b)) (signVec L x) =
        [(if rsign (p.eval a) = .zero then rsign (p.eval b) else rsign (p.eval a)) :: signVec L x] := by
      cases ha : rsign (p.eval a) <;> cases hb : rsign (p.eval b)
      · rfl
      · rfl
      · exfalso; exact (hopp.1 (rsign_eq_neg.mp ha)).not_gt (rsign_eq_pos.mp hb)
      · rfl
      · exact (hnot_both_zero.elim (fun h => h ha) (fun h => h hb)).elim
      · rfl
      · exfalso; exact (hopp.2 (rsign_eq_pos.mp ha)).not_gt (rsign_eq_neg.mp hb)
      · rfl
      · rfl
    rw [hmatch]
    change [rsign (p.eval ((a + b) / 2)) :: signVec L ((a + b) / 2)] = _
    rw [hsp,hLm]

def shiftedSamples (a b : ℝ) : List ℝ → List ℝ
  | [] => [(a + b) / 2]
  | r :: rest => ((a + r) / 2) :: midpoints (r :: rest)

theorem walk_midChain {p : Polynomial ℝ} (hdeg : 1 ≤ p.natDegree) (L : List (Polynomial ℝ))
    (b : ℝ) :
    ∀ (rs : List ℝ) (a : ℝ) (S : List ℝ),
      (a :: (rs ++ [b])).Pairwise (· < ·) →
      S.Pairwise (· < ·) →
      (∀ u, u ∈ S ↔ u ∈ Ioo a b ∧ u ∈ rootSet (p :: derivative p :: L)) →
      (∀ u, u ∈ rs ↔ u ∈ Ioo a b ∧ u ∈ rootSet (derivative p :: L)) →
      (∀ r ∈ rs, r + 1 < b) →
      (midChain a S b).map (signVec (p :: L)) =
        liftAux (rsign (p.eval b)) (rsign (p.eval a))
          (rs.map (fun r => rsign (p.eval r)))
          ((shiftedSamples a b rs).map (signVec L)) := by
  have hp : p ≠ 0 := fun h0 => by rw [h0,Polynomial.natDegree_zero] at hdeg; omega
  intro rs
  induction rs with
  | nil =>
    intro a S hpw hSpw hSmem hrsmem _
    have hab : a < b := (List.pairwise_cons.mp hpw).1 b (by simp)
    simp only [shiftedSamples,List.map_nil,List.map_cons,liftAux]
    have hno : ∀ u ∈ Ioo a b, u ∉ rootSet (derivative p :: L) := fun u hu hmem =>
      List.not_mem_nil ((hrsmem u).mpr ⟨hu,hmem⟩)
    have hSm : ∀ u, u ∈ S ↔ u ∈ Ioo a b ∧ p.eval u = 0 := fun u => by
      rw [hSmem u]
      constructor
      · rintro ⟨hu,hr⟩
        obtain ⟨q,hq,hqnz,hqe⟩ := mem_rootSet.mp hr
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hu,hqe⟩
        · exact (hno u hu (mem_rootSet.mpr ⟨q,hq',hqnz,hqe⟩)).elim
      · rintro ⟨hu,hpe⟩
        exact ⟨hu,mem_rootSet.mpr ⟨p,by simp,hp,hpe⟩⟩
    exact interval_midChain_eq hab hdeg hno S hSpw hSm ((a + b) / 2) ⟨by linarith,by linarith⟩
  | cons r rest ih =>
    intro a S hpw hSpw hSmem hrsmem hrb
    have har : a < r := (List.pairwise_cons.mp hpw).1 r (by simp)
    have hpw_r : (r :: (rest ++ [b])).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hrb_lt : r < b := (List.pairwise_cons.mp hpw_r).1 b (by simp)
    have hr_in_S : r ∈ S := by
      have hr_rs : r ∈ Ioo a b ∧ r ∈ rootSet (derivative p :: L) := (hrsmem r).mp (by simp)
      refine (hSmem r).mpr ⟨hr_rs.1,?_⟩
      obtain ⟨q,hq,hqnz,hqe⟩ := mem_rootSet.mp hr_rs.2
      exact mem_rootSet.mpr ⟨q,List.mem_cons_of_mem _ hq,hqnz,hqe⟩
    let S₁ := S.filter (fun u => decide (u < r))
    let S₂ := S.filter (fun u => decide (r < u))
    have hS1_pw : S₁.Pairwise (· < ·) := hSpw.filter _
    have hS2_pw : S₂.Pairwise (· < ·) := hSpw.filter _
    have hS_split : S = S₁ ++ r :: S₂ := by
      apply list_eq_of_pairwise_same_mem hSpw
      · rw [List.pairwise_append]
        refine ⟨hS1_pw,List.pairwise_cons.mpr ⟨fun u hu => ?_,hS2_pw⟩,fun u hu v hv => ?_⟩
        · exact of_decide_eq_true (List.mem_filter.mp hu).2
        · have hur : u < r := of_decide_eq_true (List.mem_filter.mp hu).2
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact hur
          · exact hur.trans (of_decide_eq_true (List.mem_filter.mp hv').2)
      · intro u
        simp only [List.mem_append,List.mem_cons,List.mem_filter,decide_eq_true_eq,S₁,S₂]
        constructor
        · intro hu
          rcases lt_trichotomy u r with hlt | rfl | hgt
          · exact Or.inl ⟨hu,hlt⟩
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hu,hgt⟩)
        · rintro (⟨hu,_⟩ | rfl | ⟨hu,_⟩)
          · exact hu
          · exact hr_in_S
          · exact hu
    have hno_ar : ∀ u ∈ Ioo a r, u ∉ rootSet (derivative p :: L) := fun u hu hmem => by
      have hurs : u ∈ r :: rest := (hrsmem u).mpr ⟨⟨hu.1,hu.2.trans hrb_lt⟩,hmem⟩
      rcases List.mem_cons.mp hurs with rfl | hu'
      · exact hu.2.ne rfl
      · have := (List.pairwise_cons.mp hpw_r).1 u (List.mem_append_left _ hu')
        linarith [hu.2]
    have hS1_mem : ∀ u, u ∈ S₁ ↔ u ∈ Ioo a r ∧ p.eval u = 0 := fun u => by
      simp only [S₁,List.mem_filter,decide_eq_true_eq,hSmem u]
      constructor
      · rintro ⟨⟨hu,hr⟩,hur⟩
        obtain ⟨q,hq,hqnz,hqe⟩ := mem_rootSet.mp hr
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨⟨hu.1,hur⟩,hqe⟩
        · exact (hno_ar u ⟨hu.1,hur⟩ (mem_rootSet.mpr ⟨q,hq',hqnz,hqe⟩)).elim
      · rintro ⟨hu,hpe⟩
        exact ⟨⟨⟨hu.1,hu.2.trans hrb_lt⟩,mem_rootSet.mpr ⟨p,by simp,hp,hpe⟩⟩,hu.2⟩
    have hS2_mem : ∀ u, u ∈ S₂ ↔ u ∈ Ioo r b ∧ u ∈ rootSet (p :: derivative p :: L) := fun u => by
      simp only [S₂,List.mem_filter,decide_eq_true_eq,hSmem u]
      exact ⟨fun ⟨⟨hu,hr⟩,hru⟩ => ⟨⟨hru,hu.2⟩,hr⟩,fun ⟨⟨hru,hub⟩,hr⟩ => ⟨⟨⟨har.trans hru,hub⟩,hr⟩,hru⟩⟩
    have hrest_mem : ∀ u, u ∈ rest ↔ u ∈ Ioo r b ∧ u ∈ rootSet (derivative p :: L) := fun u => by
      constructor
      · intro hu
        have hu1 := (hrsmem u).mp (List.mem_cons_of_mem _ hu)
        have hru : r < u := (List.pairwise_cons.mp hpw_r).1 u (List.mem_append_left _ hu)
        exact ⟨⟨hru,hu1.1.2⟩,hu1.2⟩
      · rintro ⟨⟨hru,hub⟩,hr⟩
        have hu1 := (hrsmem u).mpr ⟨⟨har.trans hru,hub⟩,hr⟩
        rcases List.mem_cons.mp hu1 with rfl | hu'
        · exact (hru.ne rfl).elim
        · exact hu'
    have hleft := interval_midChain_eq har hdeg hno_ar S₁ hS1_pw hS1_mem ((a + r) / 2)
      ⟨by linarith,by linarith⟩
    rw [hS_split,midChain_append,List.map_append,List.map_cons,hleft]
    cases rest with
    | nil =>
      simp only [shiftedSamples,midpoints,List.map_cons,List.map_nil,liftAux]
      congr 2
      have hmid_eq : signVec L (r + 1) = signVec L ((r + b) / 2) := by
        apply signVec_const_of_no_root
        intro u hu hur
        have hru : r < u := lt_of_lt_of_le (lt_min (by linarith) (by linarith)) hu.1
        have hub : u < b := lt_of_le_of_lt hu.2 (max_lt (hrb r (by simp)) (by linarith))
        obtain ⟨q,hq,hqnz,hqe⟩ := mem_rootSet.mp hur
        have := (hrest_mem u).mpr ⟨⟨hru,hub⟩,mem_rootSet.mpr ⟨q,List.mem_cons_of_mem _ hq,hqnz,hqe⟩⟩
        exact List.not_mem_nil this
      have hih := ih r S₂ hpw_r hS2_pw hS2_mem hrest_mem (fun _ h => (List.not_mem_nil h).elim)
      simpa [shiftedSamples,liftAux,hmid_eq] using hih
    | cons r₂ rest' =>
      simp only [shiftedSamples,midpoints,List.map_cons,liftAux]
      congr 2
      have hih := ih r S₂ hpw_r hS2_pw hS2_mem
        hrest_mem (fun u hu => hrb u (List.mem_cons_of_mem _ hu))
      simpa [shiftedSamples,midpoints] using hih

theorem signSeq_cons_eq_lift {p : Polynomial ℝ} (hdeg : 1 ≤ p.natDegree) (L : List (Polynomial ℝ)) :
    let rs := sortedRoots (derivative p :: L)
    signSeq (p :: L) =
      liftSignSeq (signAtInf p false) (signAtInf p true)
        (rs.map (fun r => rsign (p.eval r)))
        ((samples rs).map (signVec L)) := by
  intro rs
  have hp : p ≠ 0 := fun h0 => by rw [h0,Polynomial.natDegree_zero] at hdeg; omega
  obtain ⟨M1,hM1⟩ := exists_sign_atTop hp
  obtain ⟨M2,hM2⟩ := exists_sign_atBot hp
  let Rall := rootSet (p :: derivative p :: L)
  let M : ℝ := max (max (|M1| + 1) (|M2| + 1)) ((∑ r ∈ Rall, (|r| + 1)) + 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity)
    ((le_max_left _ _).trans (le_max_left _ _))
  have hM_top : M1 ≤ M := by
    have h1 : |M1| + 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    linarith [le_abs_self M1]
  have hM_bot : -M ≤ M2 := by
    have h1 : |M2| + 1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    linarith [neg_abs_le M2]
  have hR_bound : ∀ r ∈ Rall, |r| + 1 < M := by
    intro r hr
    have h1 : |r| + 1 ≤ ∑ u ∈ Rall, (|u| + 1) :=
      Finset.single_le_sum (f := fun u : ℝ => |u| + 1) (fun u _ => by positivity) hr
    have h2 : (∑ u ∈ Rall, (|u| + 1)) + 2 ≤ M := le_max_right _ _
    linarith
  have hR_in : ∀ r ∈ Rall, r ∈ Ioo (-M) M := fun r hr => by
    have := hR_bound r hr
    exact ⟨by linarith [neg_abs_le r],by linarith [le_abs_self r]⟩
  have hsub_Rall : ∀ r ∈ rootSet (derivative p :: L), r ∈ Rall := fun r hr => by
    obtain ⟨q,hq,hqnz,hqe⟩ := mem_rootSet.mp hr
    exact mem_rootSet.mpr ⟨q,List.mem_cons_of_mem _ hq,hqnz,hqe⟩
  have hsub_pL : ∀ r ∈ rootSet (p :: L), r ∈ Rall := fun r hr => by
    obtain ⟨q,hq,hqnz,hqe⟩ := mem_rootSet.mp hr
    rcases List.mem_cons.mp hq with hqp | hq'
    · subst hqp; exact mem_rootSet.mpr ⟨q,by simp,hqnz,hqe⟩
    · exact mem_rootSet.mpr ⟨q,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq'),hqnz,hqe⟩
  let S := sortedRoots (p :: derivative p :: L)
  have hS_pw : S.Pairwise (· < ·) := sortedRoots_pairwise _
  have hS_mem : ∀ u, u ∈ S ↔ u ∈ Ioo (-M) M ∧ u ∈ Rall := fun u => by
    rw [mem_sortedRoots]
    exact ⟨fun h => ⟨hR_in u h,h⟩,fun h => h.2⟩
  have hrs_mem : ∀ u, u ∈ rs ↔ u ∈ Ioo (-M) M ∧ u ∈ rootSet (derivative p :: L) := fun u => by
    rw [mem_sortedRoots]
    exact ⟨fun h => ⟨hR_in u (hsub_Rall u h),h⟩,fun h => h.2⟩
  have hpw_rs : (-M :: (rs ++ [M])).Pairwise (· < ·) := by
    rw [List.pairwise_cons]
    refine ⟨fun u hu => ?_,?_⟩
    · rcases List.mem_append.mp hu with hu' | hu'
      · exact ((hrs_mem u).mp hu').1.1
      · simp only [List.mem_singleton] at hu'; subst hu'; linarith
    · rw [List.pairwise_append]
      refine ⟨sortedRoots_pairwise _,List.pairwise_singleton _ _,fun u hu v hv => ?_⟩
      simp only [List.mem_singleton] at hv; subst hv
      exact ((hrs_mem u).mp hu).1.2
  have hpw_Sext : (-M :: (S ++ [M])).Pairwise (· < ·) := by
    rw [List.pairwise_cons]
    refine ⟨fun u hu => ?_,?_⟩
    · rcases List.mem_append.mp hu with hu' | hu'
      · exact ((hS_mem u).mp hu').1.1
      · simp only [List.mem_singleton] at hu'; subst hu'; linarith
    · rw [List.pairwise_append]
      refine ⟨hS_pw,List.pairwise_singleton _ _,fun u hu v hv => ?_⟩
      simp only [List.mem_singleton] at hv; subst hv
      exact ((hS_mem u).mp hu).1.2
  have hsub_Sext : ∀ r ∈ rootSet (p :: L), r ∈ -M :: (S ++ [M]) := fun r hr =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (mem_sortedRoots.mpr (hsub_pL r hr)))
  have hseq_eq := (dedupAdj_samples_eq hpw_Sext hsub_Sext).symm
  rw [hseq_eq]
  simp only [samples,midpoints_eq_midChain]
  have hhead_L : ∀ x y : ℝ, (∀ u ∈ Rall, x < u ∧ y < u) → signVec (p :: L) x = signVec (p :: L) y := by
    intro x y hxy
    apply signVec_const_of_no_root
    intro u hu hur
    have h1 := hxy u (hsub_pL u hur)
    have h2 : max x y < u := max_lt h1.1 h1.2
    linarith [hu.2]
  have htail_L : ∀ x y : ℝ, (∀ u ∈ Rall, u < x ∧ u < y) → signVec (p :: L) x = signVec (p :: L) y := by
    intro x y hxy
    apply signVec_const_of_no_root
    intro u hu hur
    have h1 := hxy u (hsub_pL u hur)
    have h2 : u < min x y := lt_min h1.1 h1.2
    linarith [hu.1]
  have hfirst_eq : signVec (p :: L) (-M - 1) = signVec (p :: L) (-M) :=
    hhead_L _ _ fun u hu => ⟨by linarith [(hR_in u hu).1],(hR_in u hu).1⟩
  have hlast_eq : signVec (p :: L) M = signVec (p :: L) (M + 1) :=
    htail_L _ _ fun u hu => ⟨(hR_in u hu).2,by linarith [(hR_in u hu).2]⟩
  -- Also first element of midChain (-M) S M has same signVec as -M, and last has same signVec as M!
  have hmc_head : ∃ t tail, midChain (-M) S M = t :: tail ∧
      signVec (p :: L) (-M) = signVec (p :: L) t := by
    cases hS : S with
    | nil =>
      refine ⟨(-M + M) / 2,[],rfl,?_⟩
      apply signVec_const_of_no_root
      intro u _ hur
      have huS : u ∈ S := mem_sortedRoots.mpr (hsub_pL u hur)
      rw [hS] at huS
      exact List.not_mem_nil huS
    | cons r rest =>
      refine ⟨(-M + r) / 2,r :: midChain r rest M,rfl,?_⟩
      apply hhead_L
      intro u hu
      have huS : u ∈ r :: rest := by
        have : u ∈ S := mem_sortedRoots.mpr hu
        rwa [hS] at this
      have hru : r ≤ u := by
        rcases List.mem_cons.mp huS with rfl | hu'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp (hS ▸ hS_pw)).1 u hu').le
      have hmr : -M < r := ((hS_mem r).mp (by rw [hS]; simp)).1.1
      exact ⟨(hR_in u hu).1,by linarith⟩
  have hmc_last : ∃ init t, midChain (-M) S M = init ++ [t] ∧
      signVec (p :: L) t = signVec (p :: L) M := by
    have hlast_aux : ∀ (a : ℝ) (l : List ℝ), (a :: (l ++ [M])).Pairwise (· < ·) →
        (∀ u ∈ Rall, u ∈ l → u < M) → (∀ u ∈ Rall, a < u → u ∈ l) →
        ∃ init t, midChain a l M = init ++ [t] ∧ signVec (p :: L) t = signVec (p :: L) M := by
      intro a l
      induction l generalizing a with
      | nil =>
        intro hpw _ hcov
        have haM : a < M := (List.pairwise_cons.mp hpw).1 M (by simp)
        refine ⟨[],(a + M) / 2,rfl,?_⟩
        apply htail_L
        intro u hu
        have hnot : ¬ a < u := fun h => List.not_mem_nil (hcov u hu h)
        exact ⟨by linarith, (hR_in u hu).2⟩
      | cons r rest ih =>
        intro hpw hlt hcov
        have hpw' : (r :: (rest ++ [M])).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
        have har : a < r := (List.pairwise_cons.mp hpw).1 r (by simp)
        obtain ⟨init,t,heq,hs⟩ := ih r hpw' (fun u hu hm => hlt u hu (List.mem_cons_of_mem _ hm))
          (fun u hu hru => by
            have h1 := hcov u hu (har.trans hru)
            rcases List.mem_cons.mp h1 with rfl | h2
            · exact (hru.ne rfl).elim
            · exact h2)
        exact ⟨((a + r) / 2) :: r :: init,t,by simp [midChain,heq],hs⟩
    exact hlast_aux (-M) S hpw_Sext (fun u hu _ => (hR_in u hu).2)
      (fun u hu _ => mem_sortedRoots.mpr hu)
  -- Strip leading (-M-1, -M) and trailing (M, M+1) using dedupAdj
  have hstrip : dedupAdj (((-M - 1) :: (-M :: midChain (-M) S M ++ [M, M + 1])).map (signVec (p :: L))) =
      dedupAdj ((midChain (-M) S M).map (signVec (p :: L))) := by
    simp only [List.cons_append,List.map_cons,List.map_append,List.map_nil]
    rw [hfirst_eq,dedupAdj_cons_eq,← hlast_eq]
    obtain ⟨t,tail,hmc1,ht1⟩ := hmc_head
    have hfront : dedupAdj (signVec (p :: L) (-M) :: ((midChain (-M) S M).map (signVec (p :: L)) ++
        [signVec (p :: L) M, signVec (p :: L) M])) =
        dedupAdj ((midChain (-M) S M).map (signVec (p :: L)) ++
        [signVec (p :: L) M, signVec (p :: L) M]) := by
      rw [hmc1]
      simp only [List.map_cons,List.cons_append,ht1]
      exact dedupAdj_cons_eq _ _
    rw [hfront,dedupAdj_append_same_end]
    obtain ⟨init,t2,hmc2,ht2⟩ := hmc_last
    rw [hmc2]
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append,ht2]
    exact dedupAdj_append_same_end _ _
  rw [hstrip]
  have hwalk := walk_midChain hdeg L M rs (-M) S
    hpw_rs hS_pw hS_mem hrs_mem (fun r hr => by
      have := hR_bound r (hsub_Rall r (mem_sortedRoots.mp hr))
      linarith [le_abs_self r])
  rw [hwalk,hM1 M hM_top,hM2 (-M) hM_bot]
  unfold liftSignSeq
  congr 2
  cases hrs : rs with
  | nil =>
    simp only [shiftedSamples,List.map_cons,List.map_nil]
    congr 1
    apply signVec_const_of_no_root
    intro u _ hur
    obtain ⟨q,hq,hqnz,hqe⟩ := mem_rootSet.mp hur
    have hu_rs : u ∈ rs := mem_sortedRoots.mpr
      (mem_rootSet.mpr ⟨q,List.mem_cons_of_mem _ hq,hqnz,hqe⟩)
    rw [hrs] at hu_rs
    exact List.not_mem_nil hu_rs
  | cons r rest =>
    simp only [shiftedSamples,List.map_cons]
    congr 1
    apply signVec_const_of_no_root
    intro u hu hur
    obtain ⟨q,hq,hqnz,hqe⟩ := mem_rootSet.mp hur
    have hu_rs : u ∈ r :: rest := by
      have h1 : u ∈ rs := mem_sortedRoots.mpr
        (mem_rootSet.mpr ⟨q,List.mem_cons_of_mem _ hq,hqnz,hqe⟩)
      rwa [hrs] at h1
    have hpw_rr : (r :: rest).Pairwise (· < ·) := by
      have h1 : rs.Pairwise (· < ·) := sortedRoots_pairwise _
      rwa [hrs] at h1
    have hru : r ≤ u := by
      rcases List.mem_cons.mp hu_rs with rfl | hu'
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hpw_rr).1 u hu').le
    have hmr : -M < r := ((hrs_mem r).mp (by rw [hrs]; simp)).1.1
    have humax : max ((-M + r) / 2) (r - 1) < r := max_lt (by linarith) (by linarith)
    linarith [hu.2]

end RealQE
end Weyl
