module

public import TwoTermWeylLawLean.HormanderStep

@[expose] public section
noncomputable section

open Set Filter Polynomial

namespace Weyl
namespace RealQE

theorem signTable_eq_of_signSeq_eq {G₁ G₂ : List (Polynomial ℝ)}
    (h : signSeq G₁ = signSeq G₂) : signTable G₁ = signTable G₂ := by
  rwa [← signSeq_eq_signTable G₁,← signSeq_eq_signTable G₂]

theorem roots_length_eq_of_signTable_eq {G₁ G₂ : List (Polynomial ℝ)}
    (h : signTable G₁ = signTable G₂) :
    (sortedRoots G₁).length = (sortedRoots G₂).length := by
  have hlen := congrArg List.length h
  simp only [signTable,List.length_map,samples_length] at hlen
  omega

/-- Extract the subsequence of root indices of `G` where at least one nonzero
polynomial at an index in `sub` vanishes. -/
def activeRootIndices (sub : List ℕ) (isZero : ℕ → Bool) (tab : List (List RSign)) (m : ℕ) :
    List ℕ :=
  (List.range m).filter fun k =>
    sub.any fun j => !isZero j && (((tab[2 * k + 1]?.getD [])[j]?.getD .pos) == .zero)

theorem mem_activeRootIndices_iff {G : List (Polynomial ℝ)} {sub : List ℕ}
    (hsub : ∀ j ∈ sub, j < G.length) {k : ℕ} (hk : k < (sortedRoots G).length) :
    k ∈ activeRootIndices sub (fun j => decide (G[j]?.getD 0 = 0)) (signTable G) (sortedRoots G).length ↔
      (sortedRoots G)[k] ∈ rootSet (sub.map fun j => G[j]?.getD 0) := by
  unfold activeRootIndices
  rw [List.mem_filter,List.mem_range,and_iff_right hk,List.any_eq_true]
  constructor
  · rintro ⟨j,hj,hb⟩
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,beq_iff_eq] at hb
    have hjl : j < G.length := hsub j hj
    have hGj : G[j]?.getD 0 = G[j] := by simp [List.getElem?_eq_getElem hjl]
    have htab_len : 2 * k + 1 < (signTable G).length := by
      simp [signTable,samples_length]; omega
    have hrow : (signTable G)[2 * k + 1]?.getD [] = signVec G ((sortedRoots G)[k]) := by
      rw [List.getElem?_eq_getElem htab_len,Option.getD_some]
      simp [signTable,samples_odd_eq k hk]
    rw [hrow] at hb
    have hsig : (signVec G ((sortedRoots G)[k]))[j]?.getD .pos = rsign (G[j].eval ((sortedRoots G)[k])) := by
      simp [signVec,List.getElem?_eq_getElem hjl]
    rw [hsig] at hb
    rw [mem_rootSet]
    refine ⟨G[j]?.getD 0,List.mem_map.mpr ⟨j,hj,rfl⟩,hb.1,?_⟩
    rw [hGj]
    exact rsign_eq_zero.mp hb.2
  · intro hr
    obtain ⟨q,hq_mem,hq_nz,hq_ev⟩ := mem_rootSet.mp hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq_mem
    refine ⟨j,hj,?_⟩
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,beq_iff_eq]
    have hjl : j < G.length := hsub j hj
    have hGj : G[j]?.getD 0 = G[j] := by simp [List.getElem?_eq_getElem hjl]
    have htab_len : 2 * k + 1 < (signTable G).length := by
      simp [signTable,samples_length]; omega
    have hrow : (signTable G)[2 * k + 1]?.getD [] = signVec G ((sortedRoots G)[k]) := by
      rw [List.getElem?_eq_getElem htab_len,Option.getD_some]
      simp [signTable,samples_odd_eq k hk]
    rw [hrow]
    have hsig : (signVec G ((sortedRoots G)[k]))[j]?.getD .pos = rsign (G[j].eval ((sortedRoots G)[k])) := by
      simp [signVec,List.getElem?_eq_getElem hjl]
    rw [hsig,← hGj]
    exact ⟨hq_nz,rsign_eq_zero.mpr hq_ev⟩

theorem sortedRoots_sub_eq_map {G : List (Polynomial ℝ)} {sub : List ℕ}
    (hsub : ∀ j ∈ sub, j < G.length) :
    let K := activeRootIndices sub (fun j => decide (G[j]?.getD 0 = 0)) (signTable G) (sortedRoots G).length
    sortedRoots (sub.map fun j => G[j]?.getD 0) =
      K.attach.map fun ⟨k,hk⟩ =>
        (sortedRoots G)[k]'(by
          have := (List.mem_filter.mp hk).1
          exact List.mem_range.mp this) := by
  intro K
  have hK_lt : ∀ k ∈ K, k < (sortedRoots G).length := fun k hk =>
    List.mem_range.mp (List.mem_filter.mp hk).1
  have hK_pw : K.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  apply list_eq_of_pairwise_same_mem (sortedRoots_pairwise _)
  · rw [List.pairwise_map]
    have hpw_att : K.attach.Pairwise (fun a b => a.1 < b.1) := by
      rw [← List.pairwise_map (f := Subtype.val)]
      simpa [List.map_attach_eq_pmap] using hK_pw
    refine hpw_att.imp fun {a b} hab => ?_
    exact List.pairwise_iff_getElem.mp (sortedRoots_pairwise G) a.1 b.1 (hK_lt a.1 a.2) (hK_lt b.1 b.2) hab
  · intro x
    rw [mem_sortedRoots,List.mem_map]
    constructor
    · intro hx
      have hxG : x ∈ rootSet G := by
        obtain ⟨q,hq,hqnz,hqe⟩ := mem_rootSet.mp hx
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
        have hjl : j < G.length := hsub j hj
        rw [List.getElem?_eq_getElem hjl,Option.getD_some] at hqnz hqe
        exact mem_rootSet.mpr ⟨G[j],List.getElem_mem hjl,hqnz,hqe⟩
      obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem (mem_sortedRoots.mpr hxG)
      have hkK : k ∈ K := (mem_activeRootIndices_iff hsub hk).mpr hx
      exact ⟨⟨k,hkK⟩,List.mem_attach _ _,rfl⟩
    · rintro ⟨⟨k,hkK⟩,_,rfl⟩
      exact (mem_activeRootIndices_iff hsub (hK_lt k hkK)).mp hkK

theorem signVec_getD_eq {G₁ G₂ : List (Polynomial ℝ)} {t₁ t₂ : ℝ}
    (hv : signVec G₁ t₁ = signVec G₂ t₂) (idxs : List ℕ)
    (h1 : ∀ j ∈ idxs, j < G₁.length) (h2 : ∀ j ∈ idxs, j < G₂.length) :
    signVec (idxs.map fun j => G₁[j]?.getD 0) t₁ =
      signVec (idxs.map fun j => G₂[j]?.getD 0) t₂ := by
  simp only [signVec,List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hj1 := h1 j hj
  have hj2 := h2 j hj
  have he := congrArg (fun l : List RSign => l[j]?) hv
  simp only [signVec,List.getElem?_map,List.getElem?_eq_getElem hj1,List.getElem?_eq_getElem hj2,
    Option.map_some,Option.some.injEq] at he
  simpa [Function.comp_apply,List.getElem?_eq_getElem hj1,List.getElem?_eq_getElem hj2] using he

/-- 1D Hörmander comparison step: if two lists `G₁, G₂` have the same `signSeq` and
zero-mask, and contain `derivative p`, `L`, and pseudo-remainders of `p` against
all nonzero elements of `derivative p :: L` with matching multiplier signs, then
`signSeq (p₁ :: L₁) = signSeq (p₂ :: L₂)`. -/
theorem hormander_step_1D
    {p₁ p₂ : Polynomial ℝ} {L₁ L₂ G₁ G₂ : List (Polynomial ℝ)}
    (hdeg1 : 1 ≤ p₁.natDegree) (hdeg_eq : p₁.natDegree = p₂.natDegree)
    (hlead : rsign p₁.leadingCoeff = rsign p₂.leadingCoeff)
    (hG_len : G₁.length = G₂.length)
    (hG_seq : signSeq G₁ = signSeq G₂)
    (hG_zero : ∀ (j : ℕ) (hj : j < G₁.length), G₁[j] = 0 ↔ G₂[j]'(by omega) = 0)
    (idx_d : ℕ) (hidx_d : idx_d < G₁.length)
    (hd1 : G₁[idx_d] = derivative p₁)
    (hd2 : G₂[idx_d]'(by omega) = derivative p₂)
    (idxs_L : List ℕ) (hidxs_L : ∀ j ∈ idxs_L, j < G₁.length)
    (hL1 : L₁ = idxs_L.map fun j => G₁[j]?.getD 0)
    (hL2 : L₂ = idxs_L.map fun j => G₂[j]?.getD 0)
    (hrem : ∀ j ∈ idx_d :: idxs_L, ∀ (hj : j < G₁.length), G₁[j] ≠ 0 →
      ∃ (c₁ c₂ : ℝ) (A₁ A₂ : Polynomial ℝ) (r_idx : ℕ) (hr : r_idx < G₁.length),
        c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ rsign c₁ = rsign c₂ ∧
        Polynomial.C c₁ * p₁ = A₁ * G₁[j] + G₁[r_idx] ∧
        Polynomial.C c₂ * p₂ = A₂ * G₂[j]'(by omega) + G₂[r_idx]'(by omega)) :
    signSeq (p₁ :: L₁) = signSeq (p₂ :: L₂) := by
  have hdeg2 : 1 ≤ p₂.natDegree := by omega
  have htab : signTable G₁ = signTable G₂ := signTable_eq_of_signSeq_eq hG_seq
  have hm_eq : (sortedRoots G₁).length = (sortedRoots G₂).length :=
    roots_length_eq_of_signTable_eq htab
  let sub := idx_d :: idxs_L
  have hsub1 : ∀ j ∈ sub, j < G₁.length := fun j hj => by
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact hidx_d
    · exact hidxs_L j hj'
  have hsub2 : ∀ j ∈ sub, j < G₂.length := fun j hj => by
    have := hsub1 j hj; omega
  have hsub_L1 : sub.map (fun j => G₁[j]?.getD 0) = derivative p₁ :: L₁ := by
    simp [sub,hL1,List.getElem?_eq_getElem hidx_d,hd1]
  have hsub_L2 : sub.map (fun j => G₂[j]?.getD 0) = derivative p₂ :: L₂ := by
    simp [sub,hL2,List.getElem?_eq_getElem (show idx_d < G₂.length by omega),hd2]
  have hz_eq : (fun j : ℕ => decide (G₁[j]?.getD 0 = 0)) =
      fun j : ℕ => decide (G₂[j]?.getD 0 = 0) := by
    funext j
    by_cases hj : j < G₁.length
    · simp only [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem (show j < G₂.length by omega),
        Option.getD_some,decide_eq_decide]
      exact hG_zero j hj
    · simp [List.getElem?_eq_none (not_lt.mp hj),
        List.getElem?_eq_none (show G₂.length ≤ j by omega)]
  let K := activeRootIndices sub (fun j => decide (G₁[j]?.getD 0 = 0)) (signTable G₁) (sortedRoots G₁).length
  have hK_lt1 : ∀ k ∈ K, k < (sortedRoots G₁).length := fun k hk =>
    List.mem_range.mp (List.mem_filter.mp hk).1
  have hK_lt2 : ∀ k ∈ K, k < (sortedRoots G₂).length := fun k hk => hm_eq ▸ hK_lt1 k hk
  have hrs1 : sortedRoots (derivative p₁ :: L₁) =
      K.attach.map fun ⟨k,hk⟩ => (sortedRoots G₁)[k]'(hK_lt1 k hk) := by
    rw [← hsub_L1]
    exact sortedRoots_sub_eq_map hsub1
  have hrs2 : sortedRoots (derivative p₂ :: L₂) =
      K.attach.map fun ⟨k,hk⟩ => (sortedRoots G₂)[k]'(hK_lt2 k hk) := by
    rw [← hsub_L2]
    have hK2 : activeRootIndices sub (fun j => decide (G₂[j]?.getD 0 = 0))
        (signTable G₂) (sortedRoots G₂).length = K := by
      simp only [K,hz_eq,htab,hm_eq]
    have h := sortedRoots_sub_eq_map hsub2
    rw [h]
    apply List.ext_getElem (by simp [hK2])
    intro i hi1 hi2
    simp only [List.getElem_map,List.getElem_attach]
    congr 1
    exact congrArg (fun l : List ℕ => l[i]?) hK2 |> fun he => by
      simp only [List.length_map,List.length_attach] at hi1 hi2
      simpa [List.getElem?_eq_getElem hi1,List.getElem?_eq_getElem hi2] using he
  rw [signSeq_cons_eq_lift hdeg1 L₁,signSeq_cons_eq_lift hdeg2 L₂]
  unfold liftSignSeq
  have hinf_bot : signAtInf p₁ false = signAtInf p₂ false := by
    simp [signAtInf,hdeg_eq,hlead]
  have hinf_top : signAtInf p₁ true = signAtInf p₂ true := by
    simp [signAtInf,hlead]
  have hrow_eq : ∀ s (hs1 : s < (samples (sortedRoots G₁)).length),
      signVec G₁ ((samples (sortedRoots G₁))[s]) =
        signVec G₂ ((samples (sortedRoots G₂))[s]'(by simp [samples_length,hm_eq] at hs1 ⊢; exact hs1)) := by
    intro s hs1
    have hs2 : s < (samples (sortedRoots G₂)).length := by
      simp [samples_length,hm_eq] at hs1 ⊢; exact hs1
    have hget := congrArg (fun l : List (List RSign) => l[s]?) htab
    simp only [signTable,List.getElem?_map,List.getElem?_eq_getElem hs1,
      List.getElem?_eq_getElem hs2,Option.map_some,Option.some.injEq] at hget
    exact hget
  -- 1. Show p₁ and p₂ have the exact same signs on their respective active roots!
  have hp_roots : (sortedRoots (derivative p₁ :: L₁)).map (fun r => rsign (p₁.eval r)) =
      (sortedRoots (derivative p₂ :: L₂)).map (fun r => rsign (p₂.eval r)) := by
    rw [hrs1,hrs2,List.map_map,List.map_map]
    refine List.map_congr_left fun ⟨k,hk⟩ _ => ?_
    dsimp only [Function.comp_apply]
    have hk1 := hK_lt1 k hk
    have hk2 := hK_lt2 k hk
    have hmem := (mem_activeRootIndices_iff hsub1 hk1).mp hk
    obtain ⟨q,hq_mem,hq_nz,hq_ev⟩ := mem_rootSet.mp hmem
    obtain ⟨j,hj_sub,rfl⟩ := List.mem_map.mp hq_mem
    have hj1 := hsub1 j hj_sub
    have hj2 := hsub2 j hj_sub
    rw [List.getElem?_eq_getElem hj1,Option.getD_some] at hq_nz hq_ev
    obtain ⟨c₁,c₂,A₁,A₂,r_idx,hr_lt,hc1,hc2,hcsign,heq1,heq2⟩ := hrem j hj_sub hj1 hq_nz
    have hodd := hrow_eq (2 * k + 1) (by rw [samples_length]; omega)
    rw [samples_odd_eq k hk1,samples_odd_eq k hk2] at hodd
    have hGj2_ev : G₂[j].eval ((sortedRoots G₂)[k]) = 0 := by
      have hget := congrArg (fun l : List RSign => l[j]?) hodd
      simp only [signVec,List.getElem?_map,List.getElem?_eq_getElem hj1,
        List.getElem?_eq_getElem hj2,Option.map_some,Option.some.injEq] at hget
      rw [hq_ev,rsign_eq_zero.mpr rfl] at hget
      exact rsign_eq_zero.mp hget.symm
    have hrem_ev : rsign (G₁[r_idx].eval ((sortedRoots G₁)[k])) =
        rsign (G₂[r_idx].eval ((sortedRoots G₂)[k])) := by
      have hget := congrArg (fun l : List RSign => l[r_idx]?) hodd
      have hr2 : r_idx < G₂.length := by omega
      simp only [signVec,List.getElem?_map,List.getElem?_eq_getElem hr_lt,
        List.getElem?_eq_getElem hr2,Option.map_some,Option.some.injEq] at hget
      exact hget
    have he1 := congrArg (Polynomial.eval ((sortedRoots G₁)[k])) heq1
    have he2 := congrArg (Polynomial.eval ((sortedRoots G₂)[k])) heq2
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,hq_ev,hGj2_ev,
      mul_zero,zero_add] at he1 he2
    rw [← he1,← he2,rsign_mul,rsign_mul,hcsign] at hrem_ev
    rcases lt_or_gt_of_ne hc2 with hc2n | hc2p
    · rw [rsign_eq_neg.mpr hc2n] at hrem_ev
      cases ha : rsign (p₁.eval (sortedRoots G₁)[k]) <;>
      cases hb : rsign (p₂.eval (sortedRoots G₂)[k]) <;>
      simp [ha,hb,RSign.mul] at hrem_ev ⊢
    · rw [rsign_eq_pos.mpr hc2p] at hrem_ev
      cases ha : rsign (p₁.eval (sortedRoots G₁)[k]) <;>
      cases hb : rsign (p₂.eval (sortedRoots G₂)[k]) <;>
      simp [ha,hb,RSign.mul] at hrem_ev ⊢
  -- 2. Show L₁ and L₂ have the exact same sign vectors at their respective samples!
  have hL_samples : (samples (sortedRoots (derivative p₁ :: L₁))).map (signVec L₁) =
      (samples (sortedRoots (derivative p₂ :: L₂))).map (signVec L₂) := by
    have hproj : ∀ s (hs1 : s < (samples (sortedRoots G₁)).length),
        signVec L₁ ((samples (sortedRoots G₁))[s]) =
          signVec L₂ ((samples (sortedRoots G₂))[s]'(by simp [samples_length,hm_eq] at hs1 ⊢; exact hs1)) := by
      intro s hs1
      rw [hL1,hL2]
      exact signVec_getD_eq (hrow_eq s hs1) idxs_L hidxs_L (fun j hj => by have := hidxs_L j hj; omega)
    have hL_in_rs1 : ∀ u ∈ rootSet L₁, u ∈ sortedRoots (derivative p₁ :: L₁) := fun u hu => by
      obtain ⟨q,hq,hqnz,hqe⟩ := mem_rootSet.mp hu
      exact mem_sortedRoots.mpr (mem_rootSet.mpr ⟨q,List.mem_cons_of_mem _ hq,hqnz,hqe⟩)
    have hL_in_rs2 : ∀ u ∈ rootSet L₂, u ∈ sortedRoots (derivative p₂ :: L₂) := fun u hu => by
      obtain ⟨q,hq,hqnz,hqe⟩ := mem_rootSet.mp hu
      exact mem_sortedRoots.mpr (mem_rootSet.mpr ⟨q,List.mem_cons_of_mem _ hq,hqnz,hqe⟩)
    have hK_pw : K.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hlen_rs : (sortedRoots (derivative p₁ :: L₁)).length =
        (sortedRoots (derivative p₂ :: L₂)).length := by
      rw [hrs1,hrs2,List.length_map,List.length_map]
    apply List.ext_getElem (by simp [samples_length,hlen_rs])
    intro idx hidx1 hidx2
    simp only [List.getElem_map]
    rcases Nat.even_or_odd' idx with ⟨i,rfl | rfl⟩
    · -- Even index 2*i: open interval!
      cases i with
      | zero =>
        -- Before first root: matches sample 0 of G₁ and G₂!
        have hlt1 : ∀ u ∈ rootSet L₁,
            max ((samples (sortedRoots (derivative p₁ :: L₁)))[0]'(by simp [samples_length]))
                ((samples (sortedRoots G₁))[0]'(by simp [samples_length])) < u := by
          intro u hu
          have hu1 := hL_in_rs1 u hu
          have huG : u ∈ sortedRoots G₁ := by
            rw [hrs1] at hu1
            obtain ⟨⟨k,hk⟩,_,rfl⟩ := List.mem_map.mp hu1
            exact List.getElem_mem (hK_lt1 k hk)
          have h1 : (samples (sortedRoots (derivative p₁ :: L₁)))[0]'(by simp [samples_length]) < u := by
            have := samples_pairwise (sortedRoots_pairwise (derivative p₁ :: L₁))
            obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hu1
            have hlt := List.pairwise_iff_getElem.mp this 0 (2 * j + 1)
              (by simp [samples_length]) (by simp [samples_length]; omega) (by omega)
            rwa [samples_odd_eq j hj] at hlt
          have h2 : (samples (sortedRoots G₁))[0]'(by simp [samples_length]) < u := by
            have := samples_pairwise (sortedRoots_pairwise G₁)
            obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem huG
            have hlt := List.pairwise_iff_getElem.mp this 0 (2 * j + 1)
              (by simp [samples_length]) (by simp [samples_length]; omega) (by omega)
            rwa [samples_odd_eq j hj] at hlt
          exact max_lt h1 h2
        have hlt2 : ∀ u ∈ rootSet L₂,
            max ((samples (sortedRoots (derivative p₂ :: L₂)))[0]'(by simp [samples_length]))
                ((samples (sortedRoots G₂))[0]'(by simp [samples_length])) < u := by
          intro u hu
          have hu2 := hL_in_rs2 u hu
          have huG : u ∈ sortedRoots G₂ := by
            rw [hrs2] at hu2
            obtain ⟨⟨k,hk⟩,_,rfl⟩ := List.mem_map.mp hu2
            exact List.getElem_mem (hK_lt2 k hk)
          have h1 : (samples (sortedRoots (derivative p₂ :: L₂)))[0]'(by simp [samples_length]) < u := by
            have := samples_pairwise (sortedRoots_pairwise (derivative p₂ :: L₂))
            obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hu2
            have hlt := List.pairwise_iff_getElem.mp this 0 (2 * j + 1)
              (by simp [samples_length]) (by simp [samples_length]; omega) (by omega)
            rwa [samples_odd_eq j hj] at hlt
          have h2 : (samples (sortedRoots G₂))[0]'(by simp [samples_length]) < u := by
            have := samples_pairwise (sortedRoots_pairwise G₂)
            obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem huG
            have hlt := List.pairwise_iff_getElem.mp this 0 (2 * j + 1)
              (by simp [samples_length]) (by simp [samples_length]; omega) (by omega)
            rwa [samples_odd_eq j hj] at hlt
          exact max_lt h1 h2
        have he1 := signVec_const_of_no_root (L := L₁)
          (a := (samples (sortedRoots (derivative p₁ :: L₁)))[0]'(by simp [samples_length]))
          (b := (samples (sortedRoots G₁))[0]'(by simp [samples_length]))
          fun u hu hur => by linarith [hu.2,hlt1 u hur]
        have he2 := signVec_const_of_no_root (L := L₂)
          (a := (samples (sortedRoots (derivative p₂ :: L₂)))[0]'(by simp [samples_length]))
          (b := (samples (sortedRoots G₂))[0]'(by simp [samples_length]))
          fun u hu hur => by linarith [hu.2,hlt2 u hur]
        exact he1.trans ((hproj 0 (by simp [samples_length])).trans he2.symm)
      | succ i' =>
        -- Between root i' and root i'+1 (or after root i' if i'+1 = K.length):
        -- matches sample 2 * K[i'] + 2 of G₁ and G₂!
        have hiK : i' < K.length := by
          simp [samples_length,hrs1] at hidx1; omega
        let k0 : ℕ := K[i']
        have hk0K : k0 ∈ K := List.getElem_mem hiK
        have hk01 : k0 < (sortedRoots G₁).length := hK_lt1 k0 hk0K
        have hk02 : k0 < (sortedRoots G₂).length := hK_lt2 k0 hk0K
        have hr1_eq : (sortedRoots (derivative p₁ :: L₁))[i']'(by rw [hrs1]; simp; exact hiK) =
            (sortedRoots G₁)[k0] := by
          simp [hrs1,k0]
        have hr2_eq : (sortedRoots (derivative p₂ :: L₂))[i']'(by rw [hrs2]; simp; exact hiK) =
            (sortedRoots G₂)[k0] := by
          simp [hrs2,k0]
        have hgap1 : ∀ u ∈ rootSet L₁,
            u ≤ (sortedRoots G₁)[k0] ∨
            (∀ (hnext : i' + 1 < K.length), (sortedRoots G₁)[K[i' + 1]]'(hK_lt1 _ (List.getElem_mem hnext)) ≤ u) := by
          intro u hu
          have hu1 := hL_in_rs1 u hu
          obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hu1
          have hjK : j < K.length := by rw [hrs1,List.length_map,List.length_attach] at hj; exact hj
          have hu_eq : (sortedRoots (derivative p₁ :: L₁))[j] = (sortedRoots G₁)[K[j]]'(hK_lt1 _ (List.getElem_mem hjK)) := by
            simp [hrs1]
          rw [hu_eq]
          by_cases hji : j ≤ i'
          · left
            rcases eq_or_lt_of_le hji with rfl | hlt
            · exact le_rfl
            · have hklt : K[j] < K[i'] := List.pairwise_iff_getElem.mp hK_pw j i' hjK hiK hlt
              exact (List.pairwise_iff_getElem.mp (sortedRoots_pairwise G₁) _ _ (hK_lt1 _ (List.getElem_mem hjK)) hk01 hklt).le
          · right
            intro hnext
            have hle : i' + 1 ≤ j := by omega
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact le_rfl
            · have hklt : K[i' + 1] < K[j] := List.pairwise_iff_getElem.mp hK_pw (i' + 1) j hnext hjK hlt
              exact (List.pairwise_iff_getElem.mp (sortedRoots_pairwise G₁) _ _ (hK_lt1 _ (List.getElem_mem hnext)) (hK_lt1 _ (List.getElem_mem hjK)) hklt).le
        have hgap2 : ∀ u ∈ rootSet L₂,
            u ≤ (sortedRoots G₂)[k0] ∨
            (∀ (hnext : i' + 1 < K.length), (sortedRoots G₂)[K[i' + 1]]'(hK_lt2 _ (List.getElem_mem hnext)) ≤ u) := by
          intro u hu
          have hu2 := hL_in_rs2 u hu
          obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hu2
          have hjK : j < K.length := by rw [hrs2,List.length_map,List.length_attach] at hj; exact hj
          have hu_eq : (sortedRoots (derivative p₂ :: L₂))[j] = (sortedRoots G₂)[K[j]]'(hK_lt2 _ (List.getElem_mem hjK)) := by
            simp [hrs2]
          rw [hu_eq]
          by_cases hji : j ≤ i'
          · left
            rcases eq_or_lt_of_le hji with rfl | hlt
            · exact le_rfl
            · have hklt : K[j] < K[i'] := List.pairwise_iff_getElem.mp hK_pw j i' hjK hiK hlt
              exact (List.pairwise_iff_getElem.mp (sortedRoots_pairwise G₂) _ _ (hK_lt2 _ (List.getElem_mem hjK)) hk02 hklt).le
          · right
            intro hnext
            have hle : i' + 1 ≤ j := by omega
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact le_rfl
            · have hklt : K[i' + 1] < K[j] := List.pairwise_iff_getElem.mp hK_pw (i' + 1) j hnext hjK hlt
              exact (List.pairwise_iff_getElem.mp (sortedRoots_pairwise G₂) _ _ (hK_lt2 _ (List.getElem_mem hnext)) (hK_lt2 _ (List.getElem_mem hjK)) hklt).le
        have hbetween1 : ∀ x : ℝ, (sortedRoots G₁)[k0] < x →
            (∀ (hnext : i' + 1 < K.length), x < (sortedRoots G₁)[K[i' + 1]]'(hK_lt1 _ (List.getElem_mem hnext))) →
            ∀ y : ℝ, (sortedRoots G₁)[k0] < y →
            (∀ (hnext : i' + 1 < K.length), y < (sortedRoots G₁)[K[i' + 1]]'(hK_lt1 _ (List.getElem_mem hnext))) →
            signVec L₁ x = signVec L₁ y := by
          intro x hx1 hx2 y hy1 hy2
          apply signVec_const_of_no_root
          intro u hu hur
          rcases hgap1 u hur with hle | hge
          · linarith [hu.1,lt_min hx1 hy1]
          · by_cases hnext : i' + 1 < K.length
            · linarith [hu.2,max_lt (hx2 hnext) (hy2 hnext),hge hnext]
            · -- No root of L₁ can be > (sortedRoots G₁)[k0] when i' is the last index of K!
              have hu1 := hL_in_rs1 u hur
              obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hu1
              have hjK : j < K.length := by rw [hrs1,List.length_map,List.length_attach] at hj; exact hj
              have hji : j ≤ i' := by omega
              have hu_eq : (sortedRoots (derivative p₁ :: L₁))[j] = (sortedRoots G₁)[K[j]]'(hK_lt1 _ (List.getElem_mem hjK)) := by
                simp [hrs1]
              rw [hu_eq] at hu
              have hle' : (sortedRoots G₁)[K[j]]'(hK_lt1 _ (List.getElem_mem hjK)) ≤ (sortedRoots G₁)[k0] := by
                rcases eq_or_lt_of_le hji with rfl | hlt
                · exact le_rfl
                · have hklt : K[j] < K[i'] := List.pairwise_iff_getElem.mp hK_pw j i' hjK hiK hlt
                  exact (List.pairwise_iff_getElem.mp (sortedRoots_pairwise G₁) _ _ (hK_lt1 _ (List.getElem_mem hjK)) hk01 hklt).le
              linarith [hu.1,lt_min hx1 hy1]
        have hbetween2 : ∀ x : ℝ, (sortedRoots G₂)[k0] < x →
            (∀ (hnext : i' + 1 < K.length), x < (sortedRoots G₂)[K[i' + 1]]'(hK_lt2 _ (List.getElem_mem hnext))) →
            ∀ y : ℝ, (sortedRoots G₂)[k0] < y →
            (∀ (hnext : i' + 1 < K.length), y < (sortedRoots G₂)[K[i' + 1]]'(hK_lt2 _ (List.getElem_mem hnext))) →
            signVec L₂ x = signVec L₂ y := by
          intro x hx1 hx2 y hy1 hy2
          apply signVec_const_of_no_root
          intro u hu hur
          rcases hgap2 u hur with hle | hge
          · linarith [hu.1,lt_min hx1 hy1]
          · by_cases hnext : i' + 1 < K.length
            · linarith [hu.2,max_lt (hx2 hnext) (hy2 hnext),hge hnext]
            · have hu2 := hL_in_rs2 u hur
              obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hu2
              have hjK : j < K.length := by rw [hrs2,List.length_map,List.length_attach] at hj; exact hj
              have hji : j ≤ i' := by omega
              have hu_eq : (sortedRoots (derivative p₂ :: L₂))[j] = (sortedRoots G₂)[K[j]]'(hK_lt2 _ (List.getElem_mem hjK)) := by
                simp [hrs2]
              rw [hu_eq] at hu
              have hle' : (sortedRoots G₂)[K[j]]'(hK_lt2 _ (List.getElem_mem hjK)) ≤ (sortedRoots G₂)[k0] := by
                rcases eq_or_lt_of_le hji with rfl | hlt
                · exact le_rfl
                · have hklt : K[j] < K[i'] := List.pairwise_iff_getElem.mp hK_pw j i' hjK hiK hlt
                  exact (List.pairwise_iff_getElem.mp (sortedRoots_pairwise G₂) _ _ (hK_lt2 _ (List.getElem_mem hjK)) hk02 hklt).le
              linarith [hu.1,lt_min hx1 hy1]
        have hs1_gt : (sortedRoots G₁)[k0] <
            (samples (sortedRoots (derivative p₁ :: L₁)))[2 * (i' + 1)]'(by simp [samples_length] at hidx1 ⊢; exact hidx1) := by
          have hlt := List.pairwise_iff_getElem.mp (samples_pairwise (sortedRoots_pairwise (derivative p₁ :: L₁)))
            (2 * i' + 1) (2 * (i' + 1)) (by simp [samples_length,hrs1]; omega)
            (by simp [samples_length] at hidx1 ⊢; exact hidx1) (by omega)
          rw [samples_odd_eq i' (by rw [hrs1]; simp; exact hiK),hr1_eq] at hlt
          exact hlt
        have hs1_lt : ∀ (hnext : i' + 1 < K.length),
            (samples (sortedRoots (derivative p₁ :: L₁)))[2 * (i' + 1)]'(by simp [samples_length] at hidx1 ⊢; exact hidx1) <
              (sortedRoots G₁)[K[i' + 1]]'(hK_lt1 _ (List.getElem_mem hnext)) := by
          intro hnext
          have hlt := List.pairwise_iff_getElem.mp (samples_pairwise (sortedRoots_pairwise (derivative p₁ :: L₁)))
            (2 * (i' + 1)) (2 * (i' + 1) + 1)
            (by simp [samples_length] at hidx1 ⊢; exact hidx1)
            (by simp [samples_length,hrs1]; omega) (by omega)
          rw [samples_odd_eq (i' + 1) (by rw [hrs1]; simp; exact hnext)] at hlt
          simpa [hrs1] using hlt
        have hg1_gt : (sortedRoots G₁)[k0] <
            (samples (sortedRoots G₁))[2 * k0 + 2]'(by rw [samples_length]; omega) := by
          have hlt := List.pairwise_iff_getElem.mp (samples_pairwise (sortedRoots_pairwise G₁))
            (2 * k0 + 1) (2 * k0 + 2) (by rw [samples_length]; omega) (by rw [samples_length]; omega) (by omega)
          rwa [samples_odd_eq k0 hk01] at hlt
        have hg1_lt : ∀ (hnext : i' + 1 < K.length),
            (samples (sortedRoots G₁))[2 * k0 + 2]'(by rw [samples_length]; omega) <
              (sortedRoots G₁)[K[i' + 1]]'(hK_lt1 _ (List.getElem_mem hnext)) := by
          intro hnext
          have hklt : k0 < K[i' + 1] := List.pairwise_iff_getElem.mp hK_pw i' (i' + 1) hiK hnext (by omega)
          have hlt := List.pairwise_iff_getElem.mp (samples_pairwise (sortedRoots_pairwise G₁))
            (2 * k0 + 2) (2 * K[i' + 1] + 1)
            (by rw [samples_length]; omega)
            (by rw [samples_length]; have := hK_lt1 _ (List.getElem_mem hnext); omega) (by omega)
          rwa [samples_odd_eq (K[i' + 1]) (hK_lt1 _ (List.getElem_mem hnext))] at hlt
        have hs2_gt : (sortedRoots G₂)[k0] <
            (samples (sortedRoots (derivative p₂ :: L₂)))[2 * (i' + 1)]'(by simp [samples_length] at hidx2 ⊢; exact hidx2) := by
          have hlt := List.pairwise_iff_getElem.mp (samples_pairwise (sortedRoots_pairwise (derivative p₂ :: L₂)))
            (2 * i' + 1) (2 * (i' + 1)) (by simp [samples_length,hrs2]; omega)
            (by simp [samples_length] at hidx2 ⊢; exact hidx2) (by omega)
          rw [samples_odd_eq i' (by rw [hrs2]; simp; exact hiK),hr2_eq] at hlt
          exact hlt
        have hs2_lt : ∀ (hnext : i' + 1 < K.length),
            (samples (sortedRoots (derivative p₂ :: L₂)))[2 * (i' + 1)]'(by simp [samples_length] at hidx2 ⊢; exact hidx2) <
              (sortedRoots G₂)[K[i' + 1]]'(hK_lt2 _ (List.getElem_mem hnext)) := by
          intro hnext
          have hlt := List.pairwise_iff_getElem.mp (samples_pairwise (sortedRoots_pairwise (derivative p₂ :: L₂)))
            (2 * (i' + 1)) (2 * (i' + 1) + 1)
            (by simp [samples_length] at hidx2 ⊢; exact hidx2)
            (by simp [samples_length,hrs2]; omega) (by omega)
          rw [samples_odd_eq (i' + 1) (by rw [hrs2]; simp; exact hnext)] at hlt
          simpa [hrs2] using hlt
        have hg2_gt : (sortedRoots G₂)[k0] <
            (samples (sortedRoots G₂))[2 * k0 + 2]'(by rw [samples_length]; omega) := by
          have hlt := List.pairwise_iff_getElem.mp (samples_pairwise (sortedRoots_pairwise G₂))
            (2 * k0 + 1) (2 * k0 + 2) (by rw [samples_length]; omega) (by rw [samples_length]; omega) (by omega)
          rwa [samples_odd_eq k0 hk02] at hlt
        have hg2_lt : ∀ (hnext : i' + 1 < K.length),
            (samples (sortedRoots G₂))[2 * k0 + 2]'(by rw [samples_length]; omega) <
              (sortedRoots G₂)[K[i' + 1]]'(hK_lt2 _ (List.getElem_mem hnext)) := by
          intro hnext
          have hklt : k0 < K[i' + 1] := List.pairwise_iff_getElem.mp hK_pw i' (i' + 1) hiK hnext (by omega)
          have hlt := List.pairwise_iff_getElem.mp (samples_pairwise (sortedRoots_pairwise G₂))
            (2 * k0 + 2) (2 * K[i' + 1] + 1)
            (by rw [samples_length]; omega)
            (by rw [samples_length]; have := hK_lt2 _ (List.getElem_mem hnext); omega) (by omega)
          rwa [samples_odd_eq (K[i' + 1]) (hK_lt2 _ (List.getElem_mem hnext))] at hlt
        have he1 := hbetween1 _ hs1_gt hs1_lt _ hg1_gt hg1_lt
        have he2 := hbetween2 _ hs2_gt hs2_lt _ hg2_gt hg2_lt
        exact he1.trans ((hproj (2 * k0 + 2) (by rw [samples_length]; omega)).trans he2.symm)
    · -- Odd index 2*i + 1: root i of rs, which is root K[i] of G!
      have hi1 : i < (sortedRoots (derivative p₁ :: L₁)).length := by
        simp [samples_length] at hidx1; omega
      have hi2 : i < (sortedRoots (derivative p₂ :: L₂)).length := by
        simp [samples_length] at hidx2; omega
      have hiK : i < K.length := by rw [hrs1,List.length_map,List.length_attach] at hi1; exact hi1
      rw [samples_odd_eq i hi1,samples_odd_eq i hi2]
      have hr1 : (sortedRoots (derivative p₁ :: L₁))[i] = (sortedRoots G₁)[K[i]]'(hK_lt1 _ (List.getElem_mem hiK)) := by
        simp [hrs1]
      have hr2 : (sortedRoots (derivative p₂ :: L₂))[i] = (sortedRoots G₂)[K[i]]'(hK_lt2 _ (List.getElem_mem hiK)) := by
        simp [hrs2]
      rw [hr1,hr2]
      have hp := hproj (2 * K[i] + 1) (by rw [samples_length]; have := hK_lt1 _ (List.getElem_mem hiK); omega)
      rw [samples_odd_eq (K[i]) (hK_lt1 _ (List.getElem_mem hiK)),
        samples_odd_eq (K[i]) (hK_lt2 _ (List.getElem_mem hiK))] at hp
      exact hp
  rw [hinf_bot,hinf_top,hp_roots,hL_samples]

/-- Re-indexing `signSeq`: if `L₁` and `L₂` are obtained by the same index map `f`
from `M₁` and `M₂` with `signSeq M₁ = signSeq M₂`, and `f` is surjective onto
`M₁` (Wait: even better, for ANY permutation/bijection, or moving one element to front!). -/
theorem signSeq_move_front {L₁ L₂ : List (Polynomial ℝ)} {i : ℕ}
    (hi1 : i < L₁.length) (hi2 : i < L₂.length)
    (h : signSeq (L₁[i] :: L₁.eraseIdx i) = signSeq (L₂[i] :: L₂.eraseIdx i)) :
    signSeq L₁ = signSeq L₂ := by
  have hroot : ∀ (L : List (Polynomial ℝ)) (hi : i < L.length),
      rootSet (L[i] :: L.eraseIdx i) = rootSet L := by
    intro L hi
    ext r
    simp only [mem_rootSet]
    constructor
    · rintro ⟨q,hq,hqnz,hqe⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨L[i],List.getElem_mem hi,hqnz,hqe⟩
      · exact ⟨q,List.mem_of_mem_eraseIdx hq',hqnz,hqe⟩
    · rintro ⟨q,hq,hqnz,hqe⟩
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hq
      by_cases hji : j = i
      · subst hji; exact ⟨L[j],by simp,hqnz,hqe⟩
      · refine ⟨L[j],List.mem_cons_of_mem _ ?_,hqnz,hqe⟩
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hget := List.getElem_eraseIdx_of_lt (l := L) (i := i) (j := j)
            (by rw [List.length_eraseIdx_of_lt hi]; omega) hlt
          rw [← hget]
          exact List.getElem_mem _
        · have hget := List.getElem_eraseIdx_of_ge (l := L) (i := i) (j := j - 1)
            (by rw [List.length_eraseIdx_of_lt hi]; omega) (by omega)
          have hget' : (L.eraseIdx i)[j - 1]'(by rw [List.length_eraseIdx_of_lt hi]; omega) = L[j] := by
            rw [hget]
            congr 1
            omega
          rw [← hget']
          exact List.getElem_mem _
  have hreord : ∀ (L : List (Polynomial ℝ)) (hi : i < L.length) (t : ℝ),
      signVec L t = (signVec (L[i] :: L.eraseIdx i) t).tail.insertIdx i
        ((signVec (L[i] :: L.eraseIdx i) t).headD .zero) := by
    intro L hi t
    simp only [signVec,List.map_cons,List.tail_cons,List.headD_cons]
    have hL : L = (L.eraseIdx i).insertIdx i L[i] := by
      have := List.insertIdx_eraseIdx_getElem (l := L) (n := i) hi
      exact this.symm
    conv_lhs => rw [hL]
    rw [List.map_insertIdx]
  have htab := signTable_eq_of_signSeq_eq h
  rw [signSeq_eq_signTable L₁,signSeq_eq_signTable L₂]
  have hmap : ∀ (L : List (Polynomial ℝ)) (hi : i < L.length),
      signTable L = (signTable (L[i] :: L.eraseIdx i)).map
        fun v => v.tail.insertIdx i (v.headD .zero) := by
    intro L hi
    unfold signTable
    rw [List.map_map,hroot L hi |> fun hr => show sortedRoots (L[i] :: L.eraseIdx i) = sortedRoots L by
      unfold sortedRoots; rw [hr]]
    refine List.map_congr_left fun t _ => hreord L hi t
  rw [hmap L₁ hi1,hmap L₂ hi2,htab]

end RealQE
end Weyl
