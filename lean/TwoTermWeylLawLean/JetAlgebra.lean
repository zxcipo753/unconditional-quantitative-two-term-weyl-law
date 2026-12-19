module

public import TwoTermWeylLawLean.BranchBounds
public import TwoTermWeylLawLean.JetOperations

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

variable {m d k : ℕ}

/-! ## Multi-index truncated polynomial jets -/

/-- Multi-indices in `m` variables of total degree at most `k`. -/
abbrev Mon (m k : ℕ) := {α : Fin m → Fin (k + 1) // (∑ i : Fin m, (α i).val) ≤ k}

abbrev deg (α : Mon m k) : ℕ := ∑ i : Fin m, (α.1 i).val

def zeroMon (m k : ℕ) : Mon m k :=
  ⟨fun _ => 0,by simp⟩

theorem deg_zeroMon : deg (zeroMon m k) = 0 := by
  simp [deg,zeroMon]

private theorem contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (1 : ℝ)))
  | @insert a s ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x :=
      funext fun x => Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

def monFun (β : Fin m → ℕ) (x : V m) : ℝ :=
  ∏ i : Fin m, (x i) ^ (β i)

def evalJet (a : Mon m k → ℝ) (x : V m) : ℝ :=
  ∑ α : Mon m k, a α * monFun (fun i => (α.1 i).val) x

def constJet (c : ℝ) : Mon m k → ℝ :=
  fun α => if α = zeroMon m k then c else 0

def addJet (a b : Mon m k → ℝ) : Mon m k → ℝ := fun α => a α + b α
def subJet (a b : Mon m k → ℝ) : Mon m k → ℝ := fun α => a α - b α
def smulJet (c : ℝ) (a : Mon m k → ℝ) : Mon m k → ℝ := fun α => c * a α

def mulJet (a b : Mon m k → ℝ) : Mon m k → ℝ :=
  fun γ => ∑ α : Mon m k, ∑ β : Mon m k,
    if (∀ i : Fin m, (α.1 i).val + (β.1 i).val = (γ.1 i).val) then a α * b β else 0

def powJet (a : Mon m k → ℝ) : ℕ → (Mon m k → ℝ)
  | 0 => constJet 1
  | e + 1 => mulJet (powJet a e) a

def prodJetAux (f : Fin d → Mon m k → ℝ) (β : Fin d → ℕ) : ∀ r ≤ d, Mon m k → ℝ
  | 0, _ => constJet 1
  | r + 1, hr => mulJet (prodJetAux f β r (Nat.le_of_succ_le hr)) (powJet (f ⟨r,hr⟩) (β ⟨r,hr⟩))

def prodJet (f : Fin d → Mon m k → ℝ) (β : Fin d → ℕ) : Mon m k → ℝ :=
  prodJetAux f β d le_rfl

def compJet {kd : ℕ} (c : Mon d kd → ℝ) (f : Fin d → Mon m k → ℝ) : Mon m k → ℝ :=
  fun α => ∑ β : Mon d kd, c β * prodJet f (fun j => (β.1 j).val) α

def incMon (j : Fin d) (β : Mon d k) (h : deg β < k) : Mon d k :=
  ⟨fun i => if i = j then ⟨(β.1 j).val + 1,by
      have h1 : (β.1 j).val ≤ deg β :=
        Finset.single_le_sum (f := fun i => (β.1 i).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega⟩
    else β.1 i, by
    have hsum : ∑ i : Fin d, (if i = j then (β.1 j).val + 1 else (β.1 i).val) =
        deg β + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [ite_true]
      have hrest : ∑ i ∈ Finset.univ.erase j,
          (if i = j then (β.1 j).val + 1 else (β.1 i).val) =
          ∑ i ∈ Finset.univ.erase j, (β.1 i).val :=
        Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [hrest]
      have htot : (β.1 j).val + ∑ i ∈ Finset.univ.erase j, (β.1 i).val = deg β :=
        Finset.add_sum_erase Finset.univ (fun i => (β.1 i).val) (Finset.mem_univ j)
      omega
    have hle : ∑ i : Fin d, (if i = j then (β.1 j).val + 1 else (β.1 i).val) ≤ k := by omega
    simpa [apply_ite Fin.val] using hle⟩

/-- Partial derivative along coordinate `j` of a degree-`≤ k` jet. -/
def derivJet (j : Fin d) (c : Mon d k → ℝ) : Mon d k → ℝ :=
  fun β =>
    if h : deg β < k then (((β.1 j).val + 1 : ℕ) : ℝ) * c (incMon j β h)
    else 0

/-! ## Partial derivatives of monomials -/

def freq {r : ℕ} (I : Fin r → Fin m) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun t : Fin r => I t = i).card

theorem sum_freq {r : ℕ} (I : Fin r → Fin m) : ∑ i : Fin m, freq I i = r := by
  have h : ∑ i : Fin m, (Finset.univ.filter fun t : Fin r => I t = i).card =
      (Finset.univ : Finset (Fin r)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext t
      simp
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ht1 ht2
      exact hij (ht1.symm.trans ht2)
  simpa [freq] using h

def freqMon {r : ℕ} (hr : r ≤ k) (I : Fin r → Fin m) : Mon m k :=
  ⟨fun i => ⟨freq I i,by
    have hle : freq I i ≤ ∑ j : Fin m, freq I j :=
      Finset.single_le_sum (f := fun j => freq I j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [sum_freq] at hle
    omega⟩, by simpa [sum_freq] using hr⟩

theorem deg_freqMon {r : ℕ} (hr : r ≤ k) (I : Fin r → Fin m) : deg (freqMon hr I) = r :=
  sum_freq I

theorem exists_seq_freq (β : Fin m → ℕ) :
    ∃ I : Fin (∑ i : Fin m, β i) → Fin m, ∀ i : Fin m, freq I i = β i := by
  classical
  have haux : ∀ (s : Finset (Fin m)),
      ∃ I : Fin (∑ i ∈ s, β i) → Fin m,
        ∀ i : Fin m, freq I i = if i ∈ s then β i else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun t => Fin.elim0 (by simpa using t),fun i => ?_⟩
      simp only [Finset.notMem_empty,↓reduceIte,freq]
      rw [Finset.card_eq_zero]
      ext t
      exact Fin.elim0 (by simpa using t)
    | @insert a s ha ih =>
      obtain ⟨I,hI⟩ := ih
      have hsum : ∑ i ∈ insert a s, β i = β a + ∑ i ∈ s, β i := Finset.sum_insert ha
      let J : Fin (∑ i ∈ insert a s, β i) → Fin m := fun t =>
        if h : t.val < β a then a else I ⟨t.val - β a,by omega⟩
      refine ⟨J,fun i => ?_⟩
      have hcard : freq J i = (if a = i then β a else 0) + freq I i := by
        let S1 := Finset.univ.filter fun t : Fin (∑ j ∈ insert a s, β j) => t.val < β a
        let S2 := Finset.univ.filter fun t : Fin (∑ j ∈ insert a s, β j) => ¬ t.val < β a
        have hpart : (Finset.univ.filter fun t => J t = i) =
            (S1.filter fun t => J t = i) ∪ (S2.filter fun t => J t = i) := by
          ext t
          simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,S1,S2]
          by_cases h : t.val < β a <;> simp [h]
        have hdisj : Disjoint (S1.filter fun t => J t = i) (S2.filter fun t => J t = i) := by
          rw [Finset.disjoint_left]; intro t h1 h2
          simp only [Finset.mem_filter,S1,S2,Finset.mem_univ,true_and] at h1 h2
          exact h2.1 h1.1
        rw [freq,hpart,Finset.card_union_of_disjoint hdisj]
        congr 1
        · by_cases hai : a = i
          · subst hai
            have heq : (S1.filter fun t => J t = a) = S1 := by
              ext t
              simp only [Finset.mem_filter,S1,Finset.mem_univ,true_and,and_iff_left_iff_imp]
              intro ht; simp [J,ht]
            rw [heq]
            simp only [↓reduceIte]
            refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (β a))))
                (fun (t : Fin (∑ j ∈ insert a s, β j)) (ht : t ∈ S1) =>
                  (⟨t.val,(Finset.mem_filter.mp ht).2⟩ : Fin (β a))) ?_ ?_ ?_).trans
                (by simp)
            · intro _ _; exact Finset.mem_univ _
            · intro t1 _ t2 _ h; exact Fin.ext (congrArg (Fin.val : Fin (β a) → ℕ) h)
            · intro u _
              refine ⟨⟨u.val,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u.isLt⟩,Fin.ext rfl⟩
          · rw [ite_eq_right hai]
            apply Finset.card_eq_zero.mpr
            rw [Finset.filter_eq_empty_iff]
            intro t ht
            have hlt : t.val < β a := (Finset.mem_filter.mp ht).2
            simp [J,hlt,hai]
        · refine Finset.card_bij
            (fun (t : Fin (∑ j ∈ insert a s, β j)) (ht : t ∈ S2.filter fun t => J t = i) =>
              (⟨t.val - β a,by
                have := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2; omega⟩ : Fin (∑ j ∈ s, β j)))
            ?_ ?_ ?_
          · intro t ht
            have h1 := (Finset.mem_filter.mp ht).1
            have h2 := (Finset.mem_filter.mp ht).2
            have hge : ¬ t.val < β a := (Finset.mem_filter.mp h1).2
            simp only [J,hge,↓reduceDIte] at h2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩
          · intro t1 ht1 t2 ht2 heq
            have hge1 : ¬ t1.val < β a := (Finset.mem_filter.mp (Finset.mem_filter.mp ht1).1).2
            have hge2 : ¬ t2.val < β a := (Finset.mem_filter.mp (Finset.mem_filter.mp ht2).1).2
            have hv := congrArg Fin.val heq
            exact Fin.ext (by dsimp only at hv; omega)
          · intro u hu
            have hu' : I u = i := (Finset.mem_filter.mp hu).2
            refine ⟨⟨β a + u.val,by omega⟩,?_,?_⟩
            · simp only [Finset.mem_filter,S2,Finset.mem_univ,true_and]
              have hge : ¬ β a + u.val < β a := by omega
              refine ⟨hge,?_⟩
              simp only [J,hge,↓reduceDIte]
              have hsub : (⟨β a + u.val - β a,by omega⟩ : Fin (∑ j ∈ s, β j)) = u :=
                Fin.ext (by dsimp only; omega)
              rw [hsub,hu']
            · exact Fin.ext (by dsimp only; omega)
      rw [hcard,hI i]
      by_cases hai : a = i
      · subst hai; simp [ha]
      · have hne : i ≠ a := Ne.symm hai
        simp [hai,hne]
  obtain ⟨I,hI⟩ := haux Finset.univ
  exact ⟨I,fun i => by simpa using hI i⟩

theorem monFun_smooth (β : Fin m → ℕ) : ContDiff ℝ ∞ (monFun β) :=
  contDiff_finset_prod Finset.univ _ fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow (β i)

theorem evalJet_smooth (a : Mon m k → ℝ) : ContDiff ℝ ∞ (evalJet a) :=
  ContDiff.sum fun _ _ => contDiff_const.mul (monFun_smooth _)

theorem evalJet_poly (a : Mon m k → ℝ) : poly k (evalJet a) := by
  let P : MvPolynomial (Fin m) ℝ :=
    ∑ α : Mon m k, MvPolynomial.C (a α) * ∏ i : Fin m, (MvPolynomial.X i) ^ (α.1 i).val
  refine ⟨P,?_,?_⟩
  · apply (MvPolynomial.totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro α _
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C,zero_add]
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    have hpow : ∀ i : Fin m, ((MvPolynomial.X i : MvPolynomial (Fin m) ℝ) ^ (α.1 i).val).totalDegree ≤
        (α.1 i).val := fun i => by
      simp
    exact (Finset.sum_le_sum fun i _ => hpow i).trans α.2
  · intro x
    simp [P,evalJet,monFun]

private theorem hasDeriv_monFun_axis (β : Fin m → ℕ) (j : Fin m) (x : V m) :
    fderiv ℝ (monFun β) x (axis j) =
      if β j = 0 then 0 else (β j : ℝ) * monFun (Function.update β j (β j - 1)) x := by
  have hline : HasDerivAt (fun t : ℝ => monFun β (x + t • axis j))
      (if β j = 0 then 0 else (β j : ℝ) * monFun (Function.update β j (β j - 1)) x) 0 := by
    let rest : ℝ := ∏ i ∈ Finset.univ.erase j, (x i) ^ (β i)
    have hfun : (fun t : ℝ => monFun β (x + t • axis j)) =
        fun t => (x j + t) ^ (β j) * rest := by
      funext t
      unfold monFun
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [axis]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [axis,hne]
    rw [hfun]
    have hbase : HasDerivAt (fun t : ℝ => (x j + t) ^ (β j))
        ((β j : ℝ) * (x j + 0) ^ (β j - 1) * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (x j)).pow (β j)
    have hmul := hbase.mul_const rest
    have hval : (β j : ℝ) * (x j + 0) ^ (β j - 1) * 1 * rest =
        if β j = 0 then 0 else (β j : ℝ) * monFun (Function.update β j (β j - 1)) x := by
      split_ifs with h0
      · simp [h0]
      · rw [add_zero,mul_one,mul_assoc]
        congr 1
        unfold monFun
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        simp only [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [Function.update_of_ne hne]
    rwa [hval] at hmul
  have hcomp : HasDerivAt (fun t : ℝ => monFun β (x + t • axis j))
      (fderiv ℝ (monFun β) x (axis j)) 0 := by
    have hd : HasFDerivAt (monFun β) (fderiv ℝ (monFun β) x) (x + (0 : ℝ) • axis j) := by
      simpa using ((monFun_smooth β).differentiable (by simp) x).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => x + t • axis j) (axis j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis j)).const_add x
    exact hd.comp_hasDerivAt 0 hl
  exact hcomp.unique hline

private theorem mul_descFactorial_sub_one (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    n * (n - 1).descFactorial (r - 1) = n.descFactorial r := by
  cases n with
  | zero => omega
  | succ n =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [Nat.add_sub_cancel]
      exact (Nat.succ_descFactorial_succ n r).symm

theorem partialAt_monFun : ∀ (r : ℕ) (β : Fin m → ℕ) (x : V m) (I : Fin r → Fin m),
    partialAt (monFun β) x r I =
      if ∀ i : Fin m, freq I i ≤ β i then
        (∏ i : Fin m, ((β i).descFactorial (freq I i) : ℝ)) *
          monFun (fun i => β i - freq I i) x
      else 0 := by
  intro r
  induction r with
  | zero =>
    intro β x I
    have hf0 : ∀ i, freq I i = 0 := fun i => by simp [freq]
    simp [partialAt,iteratedFDeriv_zero_apply,hf0]
  | succ r ih =>
    intro β x I
    rw [partialAt_succ (monFun_smooth β).contDiffAt]
    let j := I (Fin.last r)
    let I' : Fin r → Fin m := Fin.init I
    have hfreq : ∀ i : Fin m, freq I i = freq I' i + if i = j then 1 else 0 := by
      intro i
      unfold freq
      have hcard : (Finset.univ.filter fun t : Fin (r + 1) => I t = i).card =
          (Finset.univ.filter fun t : Fin r => I' t = i).card + (if I (Fin.last r) = i then 1 else 0) := by
        rw [Finset.card_filter,Finset.card_filter]
        exact Fin.sum_univ_castSucc (fun t : Fin (r + 1) => if I t = i then 1 else 0)
      rw [hcard]
      congr 1
      by_cases hij : i = j
      · subst hij
        change (if I (Fin.last r) = I (Fin.last r) then 1 else 0) = if I (Fin.last r) = I (Fin.last r) then 1 else 0
        rfl
      · have hne : I (Fin.last r) ≠ i := Ne.symm hij
        simp [hij,hne]
    have hfun : (fun w => fderiv ℝ (monFun β) w (axis j)) =
        fun w => if β j = 0 then 0 else (β j : ℝ) * monFun (Function.update β j (β j - 1)) w :=
      funext fun w => hasDeriv_monFun_axis β j w
    rw [hfun]
    by_cases hβ0 : β j = 0
    · simp only [hβ0,↓reduceIte]
      have hz : partialAt (fun _ : V m => (0 : ℝ)) x r I' = 0 := by
        unfold partialAt
        cases r with
        | zero => simp
        | succ r' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r')]; rfl
      rw [hz]
      have hnot : ¬ ∀ i : Fin m, freq I i ≤ β i := by
        intro h; have := h j; rw [hfreq j,hβ0] at this; simp at this
      simp [hnot]
    · simp only [hβ0,↓reduceIte]
      have hsmul : partialAt (fun w => (β j : ℝ) * monFun (Function.update β j (β j - 1)) w) x r I' =
          (β j : ℝ) * partialAt (monFun (Function.update β j (β j - 1))) x r I' := by
        unfold partialAt
        have heq : (fun w => (β j : ℝ) * monFun (Function.update β j (β j - 1)) w) =
            (β j : ℝ) • monFun (Function.update β j (β j - 1)) := rfl
        rw [heq,iteratedFDeriv_const_smul_apply ((monFun_smooth _).contDiffAt.of_le (by simp))]
        rfl
      rw [hsmul,ih (Function.update β j (β j - 1)) x I']
      have hiff : (∀ i : Fin m, freq I' i ≤ Function.update β j (β j - 1) i) ↔
          ∀ i : Fin m, freq I i ≤ β i := by
        constructor <;> intro h i
        · have hi := h i
          rw [hfreq i]
          by_cases hij : i = j
          · subst hij; simp only [Function.update_self,↓reduceIte] at hi ⊢; omega
          · simp only [Function.update_of_ne hij,hij,↓reduceIte,add_zero] at hi ⊢; exact hi
        · have hi := h i
          rw [hfreq i] at hi
          by_cases hij : i = j
          · subst hij; simp only [Function.update_self,↓reduceIte] at hi ⊢; omega
          · simp only [Function.update_of_ne hij,hij,↓reduceIte,add_zero] at hi ⊢; exact hi
      by_cases hall : ∀ i : Fin m, freq I i ≤ β i
      · have hall' : ∀ i : Fin m, freq I' i ≤ Function.update β j (β j - 1) i := hiff.mpr hall
        split_ifs
        rw [← mul_assoc]
        congr 1
        · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),← mul_assoc]
          congr 1
          · simp only [Function.update_self]
            have hfj : freq I j = freq I' j + 1 := by simpa using hfreq j
            have hdesc := mul_descFactorial_sub_one (β j) (freq I j) (by omega) (by omega)
            have hsub : freq I j - 1 = freq I' j := by omega
            rw [hsub] at hdesc
            exact_mod_cast hdesc
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i ≠ j := (Finset.mem_erase.mp hi).1
            rw [Function.update_of_ne hne,hfreq i,ite_eq_right hne,add_zero]
        · congr 1
          funext i
          by_cases hij : i = j
          · subst hij
            have hfj : freq I j = freq I' j + 1 := by simpa using hfreq j
            simp only [Function.update_self]
            omega
          · simp only [Function.update_of_ne hij,hfreq i,hij,↓reduceIte,add_zero]
      · have hall' : ¬ ∀ i : Fin m, freq I' i ≤ Function.update β j (β j - 1) i :=
          fun h => hall (hiff.mp h)
        simp [hall,hall']

theorem partialAt_monFun_zero (r : ℕ) (β : Fin m → ℕ) (I : Fin r → Fin m) :
    partialAt (monFun β) 0 r I =
      if β = freq I then ∏ i : Fin m, ((β i).factorial : ℝ) else 0 := by
  rw [partialAt_monFun]
  by_cases heq : β = freq I
  · subst heq
    have hle : ∀ i, freq I i ≤ freq I i := fun _ => le_rfl
    have hm1 : monFun (fun _ : Fin m => 0) 0 = 1 := by simp [monFun]
    split_ifs <;> simp_all [Nat.descFactorial_self]
  · simp only [heq,↓reduceIte]
    split_ifs with hle
    · have hex : ∃ i : Fin m, freq I i < β i := by
        by_contra! hall
        apply heq
        funext i
        exact le_antisymm (hall i) (hle i)
      obtain ⟨i₀,hi₀⟩ := hex
      have hm0 : monFun (fun i => β i - freq I i) 0 = 0 := by
        unfold monFun
        apply Finset.prod_eq_zero (Finset.mem_univ i₀)
        have hpos : β i₀ - freq I i₀ ≠ 0 := by omega
        simp [zero_pow hpos]
      rw [hm0,mul_zero]
    · rfl

theorem partialAt_evalJet_zero (a : Mon m k → ℝ) {r : ℕ} (hr : r ≤ k) (I : Fin r → Fin m) :
    partialAt (evalJet a) 0 r I =
      (∏ i : Fin m, ((freq I i).factorial : ℝ)) * a (freqMon hr I) := by
  have hsum : partialAt (evalJet a) 0 r I =
      ∑ α : Mon m k, a α * partialAt (monFun (fun i => (α.1 i).val)) 0 r I := by
    unfold evalJet partialAt
    rw [iteratedFDeriv_sum (fun α _ => (contDiff_const.mul (monFun_smooth _)).of_le (by simp))]
    rw [Finset.sum_apply]
    change ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => V m) ℝ (fun i => axis (I i))
        (∑ α : Mon m k, iteratedFDeriv ℝ r (fun x => a α * monFun (fun i => (α.1 i).val) x) 0) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    change iteratedFDeriv ℝ r (fun x => a α * monFun (fun i => (α.1 i).val) x) 0 (fun i => axis (I i)) = _
    have hsm : (fun x => a α * monFun (fun i => (α.1 i).val) x) =
        a α • monFun (fun i => (α.1 i).val) := rfl
    rw [hsm,iteratedFDeriv_const_smul_apply ((monFun_smooth _).contDiffAt.of_le (by simp))]
    rfl
  rw [hsum]
  rw [Finset.sum_eq_single (freqMon hr I)]
  · rw [partialAt_monFun_zero]
    have heq : (fun i => ((freqMon hr I).1 i).val) = freq I := rfl
    rw [heq]; simp only [↓reduceIte,mul_comm]; rfl
  · intro α _ hne
    rw [partialAt_monFun_zero]
    have hneq : (fun i => (α.1 i).val) ≠ freq I := by
      intro h
      apply hne
      apply Subtype.ext
      funext i
      exact Fin.ext (congrFun h i)
    rw [ite_eq_right hneq,mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem evalJet_inj {a b : Mon m k → ℝ} (h : same k (evalJet a) (evalJet b)) : a = b := by
  funext α
  obtain ⟨I,hI⟩ := exists_seq_freq (fun i => (α.1 i).val)
  have hdeg : (∑ i : Fin m, (α.1 i).val) ≤ k := α.2
  have hα : freqMon hdeg I = α := by
    apply Subtype.ext; funext i; exact Fin.ext (hI i)
  have hp : partialAt (evalJet a) 0 _ I = partialAt (evalJet b) 0 _ I := by
    unfold partialAt
    rw [h.2 _ hdeg]
  rw [partialAt_evalJet_zero a hdeg I,partialAt_evalJet_zero b hdeg I,hα] at hp
  have hfac : (∏ i : Fin m, ((freq I i).factorial : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_left_cancel₀ hfac hp

theorem poly_eq_evalJet {f : V m → ℝ} (hf : poly k f) :
    ∃ a : Mon m k → ℝ, ∀ x : V m, f x = evalJet a x := by
  obtain ⟨P,hdeg,hfe⟩ := hf
  let toFS : Mon m k → (Fin m →₀ ℕ) := fun α =>
    Finsupp.equivFunOnFinite.symm fun i => (α.1 i).val
  have htoFS_inj : Function.Injective toFS := by
    intro α β h
    apply Subtype.ext
    funext i
    have hi := congrArg (fun s : Fin m →₀ ℕ => s i) h
    exact Fin.ext (by simpa [toFS] using hi)
  let a : Mon m k → ℝ := fun α => P.coeff (toFS α)
  refine ⟨a,fun x => ?_⟩
  rw [hfe x,MvPolynomial.eval_eq']
  have hsub : P.support ⊆ Finset.univ.image toFS := by
    intro s hs
    have hsum : (∑ i : Fin m, s i) ≤ k := by
      have h1 : s.sum (fun _ e => e) ≤ P.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hs
      have h2 : s.sum (fun _ e => e) = ∑ i : Fin m, s i := by
        rw [Finsupp.sum_fintype]
        intro _; rfl
      omega
    let α : Mon m k := ⟨fun i => ⟨s i,by
      have hle : s i ≤ ∑ j : Fin m, s j :=
        Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega⟩,hsum⟩
    refine Finset.mem_image.mpr ⟨α,Finset.mem_univ α,?_⟩
    ext i
    simp [toFS,α]
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun α _ β _ h => htoFS_inj h)]
    unfold evalJet monFun a
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [toFS]
  · intro s _ hns
    rw [MvPolynomial.notMem_support_iff.mp hns,zero_mul]

/-- Extract the degree-`≤ k` monomial Taylor jet of a smooth function at `0`. -/
def taylorJet (k : ℕ) (f : V m → ℝ) : Mon m k → ℝ :=
  fun α =>
    let I := (exists_seq_freq (fun i => (α.1 i).val)).choose
    (∏ i : Fin m, ((α.1 i).val.factorial : ℝ))⁻¹ * partialAt f 0 (deg α) I

theorem evalJet_taylorJet {f : V m → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    (∀ x : V m, evalJet (taylorJet k f) x = truncate k f x) ∧
      same k (evalJet (taylorJet k f)) f := by
  obtain ⟨a,ha⟩ := poly_eq_evalJet (trunc_poly f k)
  have hsame : same k (evalJet a) f := by
    have ht := trunc_match f hf k
    have heq : evalJet a = truncate k f := funext fun x => (ha x).symm
    rw [heq]
    exact ht.eqs
  have ha_eq : a = taylorJet k f := by
    funext α
    let I := (exists_seq_freq (fun i => (α.1 i).val)).choose
    have hI : ∀ i : Fin m, freq I i = (α.1 i).val :=
      (exists_seq_freq (fun i => (α.1 i).val)).choose_spec
    have hdeg : deg α ≤ k := α.2
    have hα : freqMon hdeg I = α := by
      apply Subtype.ext; funext i; exact Fin.ext (hI i)
    have hp : partialAt (evalJet a) 0 (deg α) I = partialAt f 0 (deg α) I := by
      unfold partialAt
      rw [hsame.2 (deg α) hdeg]
    rw [partialAt_evalJet_zero a hdeg I,hα] at hp
    have hfreq_eq : (∏ i : Fin m, ((freq I i).factorial : ℝ)) =
        ∏ i : Fin m, ((α.1 i).val.factorial : ℝ) :=
      Finset.prod_congr rfl fun i _ => by rw [hI i]
    rw [hfreq_eq] at hp
    have hfac : (∏ i : Fin m, ((α.1 i).val.factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    unfold taylorJet
    change a α = (∏ i : Fin m, ((α.1 i).val.factorial : ℝ))⁻¹ * partialAt f 0 (deg α) I
    rw [← hp,inv_mul_cancel_left₀ hfac]
  subst ha_eq
  exact ⟨fun x => (ha x).symm,hsame⟩

theorem evalJet_const (c : ℝ) (x : V m) : evalJet (constJet (k := k) c) x = c := by
  unfold evalJet constJet
  rw [Finset.sum_eq_single (zeroMon m k)]
  · simp [monFun,zeroMon]
  · intro α _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem evalJet_zero (a : Mon m k → ℝ) : evalJet a 0 = a (zeroMon m k) := by
  unfold evalJet
  rw [Finset.sum_eq_single (zeroMon m k)]
  · simp [monFun,zeroMon]
  · intro α _ hne
    have hex : ∃ i : Fin m, (α.1 i).val ≠ 0 := by
      by_contra! h0
      apply hne
      apply Subtype.ext; funext i; exact Fin.ext (h0 i)
    obtain ⟨i₀,hi₀⟩ := hex
    have hm0 : monFun (fun i => (α.1 i).val) 0 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [zero_pow hi₀])
    rw [hm0,mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem evalJet_add (a b : Mon m k → ℝ) (x : V m) :
    evalJet (addJet a b) x = evalJet a x + evalJet b x := by
  simp only [evalJet,addJet,add_mul,Finset.sum_add_distrib]

theorem evalJet_sub (a b : Mon m k → ℝ) (x : V m) :
    evalJet (subJet a b) x = evalJet a x - evalJet b x := by
  simp only [evalJet,subJet,sub_mul,Finset.sum_sub_distrib]

theorem evalJet_smul (c : ℝ) (a : Mon m k → ℝ) (x : V m) :
    evalJet (smulJet c a) x = c * evalJet a x := by
  simp only [evalJet,smulJet,mul_assoc,Finset.mul_sum]

private theorem iteratedFDeriv_zero_of_partial_zero {f : V m → ℝ} {r : ℕ}
    (hf : ∀ I : Fin r → Fin m, partialAt f 0 r I = 0) :
    iteratedFDeriv ℝ r f 0 = 0 := by
  ext v
  have hv : ∀ i : Fin r, v i = ∑ j : Fin m, (v i j) • axis j := fun i => (axis_expansion (v i)).symm
  have h1 : iteratedFDeriv ℝ r f 0 v =
      ∑ I : Fin r → Fin m, (∏ i : Fin r, v i (I i)) • partialAt f 0 r I := by
    have hmap := (iteratedFDeriv ℝ r f 0).map_sum (α := fun _ : Fin r => Fin m)
      (fun i j => v i j • axis j)
    have heq : (fun i => ∑ j : Fin m, v i j • axis j) = v := funext fun i => (hv i).symm
    rw [heq] at hmap
    rw [hmap]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [(iteratedFDeriv ℝ r f 0).map_smul_univ (fun i => v i (I i)) (fun i => axis (I i))]
    rfl
  rw [h1]
  simp [hf]

theorem monFun_high_same_zero {β : Fin m → ℕ} (hgt : k < ∑ i : Fin m, β i) :
    same k (monFun β) (fun _ => 0) := by
  have h0 : monFun β 0 = 0 := by
    have hex : ∃ i : Fin m, β i ≠ 0 := by
      by_contra! h
      have hsum : ∑ i : Fin m, β i = 0 := Finset.sum_eq_zero fun i _ => h i
      omega
    obtain ⟨i₀,hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [zero_pow hi₀])
  refine ⟨h0,fun r hr => ?_⟩
  have hzr : iteratedFDeriv ℝ r (monFun β) 0 = 0 := by
    apply iteratedFDeriv_zero_of_partial_zero
    intro I
    rw [partialAt_monFun_zero]
    have hne : β ≠ freq I := by
      intro heq
      have hsum : ∑ i : Fin m, β i = r := by rw [heq,sum_freq]
      omega
    simp [hne]
  rw [hzr]
  cases r with
  | zero =>
    ext v; simp
  | succ r =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]; rfl

theorem evalJet_mul_same (a b : Mon m k → ℝ) :
    same k (evalJet (mulJet a b)) (fun x => evalJet a x * evalJet b x) := by
  have hdiff : ∀ x : V m, evalJet a x * evalJet b x - evalJet (mulJet a b) x =
      ∑ p : Mon m k × Mon m k,
        if k < deg p.1 + deg p.2 then
          (a p.1 * b p.2) * monFun (fun i => (p.1.1 i).val + (p.2.1 i).val) x
        else 0 := by
    intro x
    have hprod : evalJet a x * evalJet b x =
        ∑ p : Mon m k × Mon m k,
          (a p.1 * b p.2) * monFun (fun i => (p.1.1 i).val + (p.2.1 i).val) x := by
      unfold evalJet
      rw [Finset.sum_mul_sum,← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      have hm : monFun (fun i => (p.1.1 i).val) x * monFun (fun i => (p.2.1 i).val) x =
          monFun (fun i => (p.1.1 i).val + (p.2.1 i).val) x := by
        unfold monFun
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm
      calc a p.1 * monFun (fun i => (p.1.1 i).val) x * (b p.2 * monFun (fun i => (p.2.1 i).val) x)
          = (a p.1 * b p.2) * (monFun (fun i => (p.1.1 i).val) x * monFun (fun i => (p.2.1 i).val) x) := by ring
        _ = (a p.1 * b p.2) * monFun (fun i => (p.1.1 i).val + (p.2.1 i).val) x := by rw [hm]
    have hlow : evalJet (mulJet a b) x =
        ∑ p : Mon m k × Mon m k,
          if deg p.1 + deg p.2 ≤ k then
            (a p.1 * b p.2) * monFun (fun i => (p.1.1 i).val + (p.2.1 i).val) x
          else 0 := by
      unfold evalJet mulJet
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      trans ∑ α : Mon m k, ∑ β : Mon m k,
          ∑ γ : Mon m k, (if ∀ i : Fin m, (α.1 i).val + (β.1 i).val = (γ.1 i).val then a α * b β else 0) *
            monFun (fun i => (γ.1 i).val) x
      · refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
      · rw [← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hle : deg p.1 + deg p.2 ≤ k
        · simp only [hle,↓reduceIte]
          let γ₀ : Mon m k := ⟨fun i => ⟨(p.1.1 i).val + (p.2.1 i).val,by
            have h1 : (p.1.1 i).val + (p.2.1 i).val ≤ deg p.1 + deg p.2 := by
              have h1a : (p.1.1 i).val ≤ deg p.1 :=
                Finset.single_le_sum (f := fun j => (p.1.1 j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              have h1b : (p.2.1 i).val ≤ deg p.2 :=
                Finset.single_le_sum (f := fun j => (p.2.1 j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
            omega⟩,by
            have hsum : ∑ i : Fin m, ((p.1.1 i).val + (p.2.1 i).val) = deg p.1 + deg p.2 :=
              Finset.sum_add_distrib
            simpa [hsum] using hle⟩
          rw [Finset.sum_eq_single γ₀]
          · simp [γ₀]
          · intro γ _ hne
            have hnot : ¬ ∀ i : Fin m, (p.1.1 i).val + (p.2.1 i).val = (γ.1 i).val := by
              intro hall
              apply hne
              apply Subtype.ext; funext i; exact Fin.ext (hall i).symm
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hle,↓reduceIte]
          apply Finset.sum_eq_zero
          intro γ _
          have hnot : ¬ ∀ i : Fin m, (p.1.1 i).val + (p.2.1 i).val = (γ.1 i).val := by
            intro hall
            have hsum : deg p.1 + deg p.2 = deg γ := by
              unfold deg; rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => hall i
            have hγ : deg γ ≤ k := γ.2
            exact hle (by omega)
          simp [hnot]
    rw [hprod,hlow,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hle : deg p.1 + deg p.2 ≤ k
    · have hngt : ¬ k < deg p.1 + deg p.2 := by omega
      simp [hle,hngt]
    · have hgt : k < deg p.1 + deg p.2 := by omega
      simp [hle,hgt]
  have hzero : same k (fun x => evalJet a x * evalJet b x - evalJet (mulJet a b) x) (fun _ => 0) := by
    have heq : (fun x => evalJet a x * evalJet b x - evalJet (mulJet a b) x) =
        fun x => ∑ p : Mon m k × Mon m k,
          if k < deg p.1 + deg p.2 then
            (a p.1 * b p.2) * monFun (fun i => (p.1.1 i).val + (p.2.1 i).val) x
          else 0 := funext hdiff
    rw [heq]
    have hsum_same : ∀ (s : Finset (Mon m k × Mon m k)),
        same k (fun x => ∑ p ∈ s,
          if k < deg p.1 + deg p.2 then
            (a p.1 * b p.2) * monFun (fun i => (p.1.1 i).val + (p.2.1 i).val) x
          else 0) (fun _ => 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        exact ⟨rfl,fun _ _ => rfl⟩
      | @insert p s hp ih =>
        have hterm : same k (fun x =>
            if k < deg p.1 + deg p.2 then
              (a p.1 * b p.2) * monFun (fun i => (p.1.1 i).val + (p.2.1 i).val) x
            else 0) (fun _ => 0) := by
          split_ifs with hgt
          · have hgt' : k < ∑ i : Fin m, ((p.1.1 i).val + (p.2.1 i).val) := by
              rw [Finset.sum_add_distrib]; exact hgt
            have hm : Match k (monFun (fun i => (p.1.1 i).val + (p.2.1 i).val)) (fun _ => 0) :=
              ⟨(monFun_smooth _).contDiffAt,contDiffAt_const,monFun_high_same_zero hgt'⟩
            have hsm := (Match.refl (f := fun _ : V m => a p.1 * b p.2) contDiffAt_const).smul hm
            simpa using hsm.eqs
          · exact ⟨rfl,fun _ _ => rfl⟩
        have h1 : Match k (fun x =>
            if k < deg p.1 + deg p.2 then
              (a p.1 * b p.2) * monFun (fun i => (p.1.1 i).val + (p.2.1 i).val) x
            else 0) (fun _ => 0) := by
          refine ⟨?_,contDiffAt_const,hterm⟩
          split_ifs
          · exact (contDiff_const.mul (monFun_smooth _)).contDiffAt
          · exact contDiffAt_const
        have h2 : Match k (fun x => ∑ q ∈ s,
            if k < deg q.1 + deg q.2 then
              (a q.1 * b q.2) * monFun (fun i => (q.1.1 i).val + (q.2.1 i).val) x
            else 0) (fun _ => 0) := by
          refine ⟨ContDiff.contDiffAt (ContDiff.sum fun q _ => ?_),contDiffAt_const,ih⟩
          split_ifs
          · exact contDiff_const.mul (monFun_smooth _)
          · exact contDiff_const
        have hadd := (h1.add h2).eqs
        have hfun : (fun x => ∑ q ∈ insert p s,
            if k < deg q.1 + deg q.2 then
              (a q.1 * b q.2) * monFun (fun i => (q.1.1 i).val + (q.2.1 i).val) x
            else 0) =
            fun x => (if k < deg p.1 + deg p.2 then
              (a p.1 * b p.2) * monFun (fun i => (p.1.1 i).val + (p.2.1 i).val) x
            else 0) + ∑ q ∈ s,
            if k < deg q.1 + deg q.2 then
              (a q.1 * b q.2) * monFun (fun i => (q.1.1 i).val + (q.2.1 i).val) x
            else 0 := funext fun x => Finset.sum_insert hp
        rw [hfun]
        simpa using hadd
    exact hsum_same Finset.univ
  have hM1 : Match k (fun x => evalJet a x * evalJet b x - evalJet (mulJet a b) x) (fun _ => 0) :=
    ⟨((evalJet_smooth a).mul (evalJet_smooth b)).sub (evalJet_smooth (mulJet a b)) |>.contDiffAt,
      contDiffAt_const,hzero⟩
  have hM2 : Match k (evalJet (mulJet a b)) (evalJet (mulJet a b)) :=
    Match.refl (evalJet_smooth _).contDiffAt
  have hadd := (hM1.add hM2).eqs
  have hclean : same k (fun x => evalJet a x * evalJet b x) (evalJet (mulJet a b)) := by
    simpa [sub_add_cancel,zero_add] using hadd
  exact ⟨hclean.1.symm,fun i hi => (hclean.2 i hi).symm⟩

theorem evalJet_pow_same (a : Mon m k → ℝ) (e : ℕ) :
    same k (evalJet (powJet a e)) (fun x => (evalJet a x) ^ e) := by
  induction e with
  | zero =>
    have heq : evalJet (powJet a 0) = fun _ => (1 : ℝ) := funext (evalJet_const 1)
    rw [heq]; exact ⟨rfl,fun _ _ => rfl⟩
  | succ e ih =>
    have h1 : Match k (evalJet (powJet a e)) (fun x => (evalJet a x) ^ e) :=
      ⟨(evalJet_smooth _).contDiffAt,((evalJet_smooth a).pow e).contDiffAt,ih⟩
    have h2 : Match k (evalJet a) (evalJet a) := Match.refl (evalJet_smooth a).contDiffAt
    have hm : Match k (fun x => evalJet (powJet a e) x * evalJet a x)
        (fun x => (evalJet a x) ^ (e + 1)) := by
      simpa [pow_succ] using h1.smul h2
    exact (evalJet_mul_same (powJet a e) a).trans hm.eqs

theorem evalJet_prodJet_same (f : Fin d → Mon m k → ℝ) (β : Fin d → ℕ) :
    same k (evalJet (prodJet f β)) (fun x => monFun β (WithLp.toLp 2 fun j => evalJet (f j) x)) := by
  have haux : ∀ (r : ℕ) (hr : r ≤ d),
      same k (evalJet (prodJetAux f β r hr))
        (fun x => ∏ j : Fin r, (evalJet (f ⟨j.val,by omega⟩) x) ^ (β ⟨j.val,by omega⟩)) := by
    intro r
    induction r with
    | zero =>
      intro hr
      have heq : evalJet (prodJetAux f β 0 hr) = fun _ => (1 : ℝ) := funext (evalJet_const 1)
      rw [heq]; exact ⟨rfl,fun _ _ => rfl⟩
    | succ r ih =>
      intro hr
      have h1 : Match k (evalJet (prodJetAux f β r (Nat.le_of_succ_le hr)))
          (fun x => ∏ j : Fin r, (evalJet (f ⟨j.val,by omega⟩) x) ^ (β ⟨j.val,by omega⟩)) :=
        ⟨(evalJet_smooth _).contDiffAt,
          (contDiff_finset_prod Finset.univ _ fun j _ => ((evalJet_smooth _).pow _)).contDiffAt,
          ih (Nat.le_of_succ_le hr)⟩
      have h2 : Match k (evalJet (powJet (f ⟨r,hr⟩) (β ⟨r,hr⟩)))
          (fun x => (evalJet (f ⟨r,hr⟩) x) ^ (β ⟨r,hr⟩)) :=
        ⟨(evalJet_smooth _).contDiffAt,((evalJet_smooth _).pow _).contDiffAt,
          evalJet_pow_same _ _⟩
      have hm := (h1.smul h2).eqs
      have hmul := (evalJet_mul_same _ _).trans hm
      have hprod : (fun x : V m =>
          (∏ j : Fin r, (evalJet (f ⟨j.val,by omega⟩) x) ^ (β ⟨j.val,by omega⟩)) *
            (evalJet (f ⟨r,hr⟩) x) ^ (β ⟨r,hr⟩)) =
          fun x => ∏ j : Fin (r + 1), (evalJet (f ⟨j.val,by omega⟩) x) ^ (β ⟨j.val,by omega⟩) := by
        funext x
        exact (Fin.prod_univ_castSucc (fun j : Fin (r + 1) =>
          (evalJet (f ⟨j.val,by omega⟩) x) ^ (β ⟨j.val,by omega⟩))).symm
      simpa [prodJetAux,hprod] using hmul
  simpa [prodJet,monFun] using haux d le_rfl

theorem evalJet_compJet_same {kd : ℕ} (c : Mon d kd → ℝ) (f : Fin d → Mon m k → ℝ) :
    same k (evalJet (compJet c f))
      (fun x => evalJet c (WithLp.toLp 2 fun j => evalJet (f j) x)) := by
  have heq : evalJet (compJet c f) =
      fun x => ∑ β : Mon d kd, c β * evalJet (prodJet f (fun j => (β.1 j).val)) x := by
    funext x
    unfold evalJet compJet
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by ring
  rw [heq]
  have haux : ∀ s : Finset (Mon d kd),
      same k (fun x => ∑ β ∈ s, c β * evalJet (prodJet f (fun j => (β.1 j).val)) x)
        (fun x => ∑ β ∈ s, c β * monFun (fun j => (β.1 j).val) (WithLp.toLp 2 fun j => evalJet (f j) x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨rfl,fun _ _ => rfl⟩
    | @insert β s hβ ih =>
      have ht : Match k (fun x => c β * evalJet (prodJet f (fun j => (β.1 j).val)) x)
          (fun x => c β * monFun (fun j => (β.1 j).val) (WithLp.toLp 2 fun j => evalJet (f j) x)) := by
        have hp : Match k (evalJet (prodJet f (fun j => (β.1 j).val)))
            (fun x => monFun (fun j => (β.1 j).val) (WithLp.toLp 2 fun j => evalJet (f j) x)) :=
          ⟨(evalJet_smooth _).contDiffAt,
            (contDiff_finset_prod Finset.univ _ fun j _ => ((evalJet_smooth (f j)).pow _)).contDiffAt,
            evalJet_prodJet_same f _⟩
        exact (Match.refl (f := fun _ : V m => c β) contDiffAt_const).smul hp
      have hr : Match k (fun x => ∑ γ ∈ s, c γ * evalJet (prodJet f (fun j => (γ.1 j).val)) x)
          (fun x => ∑ γ ∈ s, c γ * monFun (fun j => (γ.1 j).val) (WithLp.toLp 2 fun j => evalJet (f j) x)) :=
        ⟨(ContDiff.sum fun γ _ => contDiff_const.mul (evalJet_smooth _)).contDiffAt,
          (ContDiff.sum fun γ _ => contDiff_const.mul
            (contDiff_finset_prod Finset.univ _ fun j _ => (evalJet_smooth _).pow _)).contDiffAt,
          ih⟩
      have hadd := (ht.add hr).eqs
      have h1 : (fun x => ∑ γ ∈ insert β s, c γ * evalJet (prodJet f (fun j => (γ.1 j).val)) x) =
          fun x => c β * evalJet (prodJet f (fun j => (β.1 j).val)) x +
            ∑ γ ∈ s, c γ * evalJet (prodJet f (fun j => (γ.1 j).val)) x :=
        funext fun x => Finset.sum_insert hβ
      have h2 : (fun x => ∑ γ ∈ insert β s, c γ * monFun (fun j => (γ.1 j).val) (WithLp.toLp 2 fun j => evalJet (f j) x)) =
          fun x => c β * monFun (fun j => (β.1 j).val) (WithLp.toLp 2 fun j => evalJet (f j) x) +
            ∑ γ ∈ s, c γ * monFun (fun j => (γ.1 j).val) (WithLp.toLp 2 fun j => evalJet (f j) x) :=
        funext fun x => Finset.sum_insert hβ
      rw [h1,h2]; exact hadd
  exact haux Finset.univ

theorem evalJet_derivJet (j : Fin d) (c : Mon d k → ℝ) (x : V d) :
    evalJet (derivJet j c) x = gradient (evalJet c) x j := by
  rw [gradient_coord_eq j]
  have hfderiv : fderiv ℝ (evalJet c) x (axis j) =
      ∑ α : Mon d k, c α * fderiv ℝ (monFun (fun i => (α.1 i).val)) x (axis j) := by
    unfold evalJet
    have hd : ∀ α : Mon d k, DifferentiableAt ℝ (fun y => c α * monFun (fun i => (α.1 i).val) y) x :=
      fun α => (contDiff_const.mul (monFun_smooth _)).differentiable (by simp) x
    rw [fderiv_fun_sum (fun α _ => hd α)]
    change ContinuousLinearMap.apply ℝ ℝ (axis j) (∑ α : Mon d k, fderiv ℝ (fun y => c α * monFun (fun i => (α.1 i).val) y) x) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    change fderiv ℝ (fun y => c α * monFun (fun i => (α.1 i).val) y) x (axis j) = _
    rw [fderiv_const_mul ((monFun_smooth _).differentiable (by simp) x)]
    rfl
  rw [hfderiv]
  simp only [hasDeriv_monFun_axis]
  unfold evalJet derivJet
  let S1 := Finset.univ.filter fun β : Mon d k => deg β < k
  let S2 := Finset.univ.filter fun α : Mon d k => (α.1 j).val ≠ 0
  have hLHS : ∑ β : Mon d k,
      (if h : deg β < k then (((β.1 j).val + 1 : ℕ) : ℝ) * c (incMon j β h) else 0) *
        monFun (fun i => (β.1 i).val) x =
      ∑ β ∈ S1,
        (if h : deg β < k then c (incMon j β h) else 0) *
          ((((β.1 j).val + 1 : ℕ) : ℝ) * monFun (fun i => (β.1 i).val) x) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun β : Mon d k => deg β < k)]
    have h0 : ∑ β ∈ Finset.univ.filter (fun β : Mon d k => ¬ deg β < k),
        (if h : deg β < k then (((β.1 j).val + 1 : ℕ) : ℝ) * c (incMon j β h) else 0) *
          monFun (fun i => (β.1 i).val) x = 0 :=
      Finset.sum_eq_zero fun β hβ => by
        have hn : ¬ deg β < k := (Finset.mem_filter.mp hβ).2
        simp [hn]
    rw [h0,add_zero]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hlt : deg β < k := (Finset.mem_filter.mp hβ).2
    simp only [hlt,↓reduceDIte]; ring
  have hRHS : ∑ α : Mon d k, c α *
      (if (α.1 j).val = 0 then 0
        else ((α.1 j).val : ℝ) * monFun (Function.update (fun i => (α.1 i).val) j ((α.1 j).val - 1)) x) =
      ∑ α ∈ S2, c α * (((α.1 j).val : ℝ) *
        monFun (Function.update (fun i => (α.1 i).val) j ((α.1 j).val - 1)) x) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun α : Mon d k => (α.1 j).val ≠ 0)]
    have h0 : ∑ α ∈ Finset.univ.filter (fun α : Mon d k => ¬ (α.1 j).val ≠ 0),
        c α * (if (α.1 j).val = 0 then 0
          else ((α.1 j).val : ℝ) *
            monFun (Function.update (fun i => (α.1 i).val) j ((α.1 j).val - 1)) x) = 0 :=
      Finset.sum_eq_zero fun α hα => by
        have hz : (α.1 j).val = 0 := not_not.mp (Finset.mem_filter.mp hα).2
        simp [hz]
    rw [h0,add_zero]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hne : (α.1 j).val ≠ 0 := (Finset.mem_filter.mp hα).2
    simp [hne]
  rw [hLHS,hRHS]
  refine Finset.sum_bij (fun β (hβ : β ∈ S1) => incMon j β (Finset.mem_filter.mp hβ).2)
    ?_ ?_ ?_ ?_
  · intro β hβ
    simp [S2,incMon]
  · intro β1 hβ1 β2 hβ2 heq
    apply Subtype.ext; funext i
    have hi := congrArg (fun γ : Mon d k => (γ.1 i).val) heq
    by_cases hij : i = j
    · subst hij; simp only [incMon,↓reduceIte] at hi; exact Fin.ext (by omega)
    · simp only [incMon,hij,↓reduceIte] at hi; exact Fin.ext hi
  · intro α hα
    have hne : (α.1 j).val ≠ 0 := (Finset.mem_filter.mp hα).2
    let β : Mon d k := ⟨fun i => if i = j then ⟨(α.1 j).val - 1,by have := (α.1 j).isLt; omega⟩ else α.1 i,by
      have hsum : ∑ i : Fin d, (if i = j then (α.1 j).val - 1 else (α.1 i).val) + 1 = deg α := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [ite_true]
        have hrest : ∑ i ∈ Finset.univ.erase j, (if i = j then (α.1 j).val - 1 else (α.1 i).val) =
            ∑ i ∈ Finset.univ.erase j, (α.1 i).val :=
          Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
        rw [hrest]
        have htot : (α.1 j).val + ∑ i ∈ Finset.univ.erase j, (α.1 i).val = deg α :=
          Finset.add_sum_erase Finset.univ (fun i => (α.1 i).val) (Finset.mem_univ j)
        dsimp only [deg] at htot ⊢
        omega
      have hαd : deg α ≤ k := α.2
      have hle : ∑ i : Fin d, (if i = j then (α.1 j).val - 1 else (α.1 i).val) ≤ k := by omega
      simpa [apply_ite Fin.val] using hle⟩
    have hβ_lt : deg β < k := by
      have hsum : deg β + 1 = deg α := by
        unfold deg
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hself : (β.1 j).val = (α.1 j).val - 1 := by simp [β]
        have hrest : ∑ i ∈ Finset.univ.erase j, (β.1 i).val =
            ∑ i ∈ Finset.univ.erase j, (α.1 i).val :=
          Finset.sum_congr rfl fun i hi => by simp [β,(Finset.mem_erase.mp hi).1]
        rw [hself,hrest]
        have htot : (α.1 j).val + ∑ i ∈ Finset.univ.erase j, (α.1 i).val = deg α :=
          Finset.add_sum_erase Finset.univ (fun i => (α.1 i).val) (Finset.mem_univ j)
        dsimp only [deg] at htot ⊢
        omega
      have hαd : deg α ≤ k := α.2
      omega
    refine ⟨β,Finset.mem_filter.mpr ⟨Finset.mem_univ β,hβ_lt⟩,?_⟩
    apply Subtype.ext; funext i
    by_cases hij : i = j
    · subst hij; apply Fin.ext; simp only [incMon,β,↓reduceIte]; omega
    · simp [incMon,β,hij]
  · intro β hβ
    have hlt : deg β < k := (Finset.mem_filter.mp hβ).2
    simp only [hlt,↓reduceDIte]
    congr 1
    congr 1
    · simp [incMon]
    · congr 1
      funext i
      by_cases hij : i = j
      · subst hij; simp [incMon,Function.update_self]
      · simp [incMon,hij]

/-- Any degree-`≤ k` polynomial centered at `y` has an exact `evalJet` representation. -/
theorem poly_centered_eq_evalJet {r : V d → ℝ} (hr : poly k r) (y : V d) :
    ∃ c : Mon d k → ℝ, ∀ x : V d, r x = evalJet c (x - y) := by
  have hshift : poly k (fun v : V d => r (y + v)) := by
    obtain ⟨P,hdeg,hre⟩ := hr
    let Q : MvPolynomial (Fin d) ℝ :=
      MvPolynomial.aeval (fun i : Fin d => MvPolynomial.C (y i) + MvPolynomial.X i) P
    refine ⟨Q,?_,?_⟩
    · have h1 : ∀ q : MvPolynomial (Fin d) ℝ,
          (MvPolynomial.aeval (fun i : Fin d => MvPolynomial.C (y i) + MvPolynomial.X i) q).totalDegree ≤
          q.totalDegree := by
        intro q
        rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq']
        apply (MvPolynomial.totalDegree_finsetSum _ _).trans
        apply Finset.sup_le
        intro s hs
        apply (MvPolynomial.totalDegree_mul _ _).trans
        rw [MvPolynomial.algebraMap_eq,MvPolynomial.totalDegree_C,zero_add]
        apply (MvPolynomial.totalDegree_finsetProd _ _).trans
        have hterm : ∀ i : Fin d,
            ((MvPolynomial.C (y i) + MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ s i).totalDegree ≤ s i := by
          intro i
          have hlin : (MvPolynomial.C (y i) + MvPolynomial.X i : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
            apply (MvPolynomial.totalDegree_add _ _).trans
            simp [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X]
          have hpow := MvPolynomial.totalDegree_pow (MvPolynomial.C (y i) + MvPolynomial.X i : MvPolynomial (Fin d) ℝ) (s i)
          exact hpow.trans (by simpa using Nat.mul_le_mul_left (s i) hlin)
        have hsum_le : (∑ i : Fin d, ((MvPolynomial.C (y i) + MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ s i).totalDegree) ≤
            s.sum fun _ e => e := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.sum_le_sum fun i _ => hterm i
        exact hsum_le.trans
          (Finset.le_sup (f := fun s : Fin d →₀ ℕ => s.sum fun _ e => e) hs)
      exact (h1 P).trans hdeg
    · intro v
      dsimp only
      rw [hre (y + v)]
      have heval : ∀ q : MvPolynomial (Fin d) ℝ,
          MvPolynomial.eval (fun i => y i + v i) q =
            MvPolynomial.eval (fun i => v i)
              (MvPolynomial.aeval (fun i => MvPolynomial.C (y i) + MvPolynomial.X i) q) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C a => simp
        | add p₁ p₂ ih1 ih2 => simp [ih1,ih2]
        | mul_X p₁ i ih1 => simp [ih1]
      exact heval P
  obtain ⟨c,hc⟩ := poly_eq_evalJet hshift
  exact ⟨c,fun x => by simpa [add_sub_cancel] using hc (x - y)⟩

theorem partialAt_shift {f : V d → ℝ} (y : V d) (r : ℕ) (I : Fin r → Fin d) :
    partialAt (fun x => f (x - y)) y r I = partialAt f 0 r I := by
  unfold partialAt
  have hfun : (fun x : V d => f (x - y)) = fun x => f (x + (-y)) := funext fun x => by rw [sub_eq_add_neg]
  rw [hfun,iteratedFDeriv_comp_add_right,add_neg_cancel]

/-- Boundedness of a centered `evalJet` polynomial is equivalent to weighted coefficient bounds. -/
theorem bounded_evalJet_centered_iff (c : Mon d k → ℝ) (y : V d) (U : ℝ) :
    bounded (fun x => evalJet c (x - y)) y k U ↔
      ∀ α : Mon d k, |(∏ i : Fin d, ((α.1 i).val.factorial : ℝ)) * c α| ≤ U := by
  constructor
  · intro hb α
    obtain ⟨I,hI⟩ := exists_seq_freq (fun i => (α.1 i).val)
    have hdeg : deg α ≤ k := α.2
    have hα : freqMon hdeg I = α := by apply Subtype.ext; funext i; exact Fin.ext (hI i)
    have h := hb (deg α) hdeg I
    rw [partialAt_shift,partialAt_evalJet_zero c hdeg I,hα] at h
    have hfe : (∏ i : Fin d, ((freq I i).factorial : ℝ)) = ∏ i : Fin d, ((α.1 i).val.factorial : ℝ) :=
      Finset.prod_congr rfl fun i _ => by rw [hI i]
    rwa [hfe] at h
  · intro hc r hr I
    rw [partialAt_shift,partialAt_evalJet_zero c hr I]
    have h := hc (freqMon hr I)
    simpa [freqMon] using h

/-- Explicit linear formula for the diagonal `r`-th directional derivative of `evalJet a`. -/
theorem iteratedFDeriv_evalJet_diag (a : Mon m k → ℝ) {r : ℕ} (hr : r ≤ k) (v : V m) :
    iteratedFDeriv ℝ r (evalJet a) 0 (fun _ => v) =
      (r.factorial : ℝ) * ∑ α : Mon m k,
        if deg α = r then a α * monFun (fun i => (α.1 i).val) v else 0 := by
  have htr : ∀ x : V m, truncate k (evalJet a) x = evalJet a x := by
    obtain ⟨b,hb⟩ := poly_eq_evalJet (trunc_poly (evalJet a) k)
    have hsame : same k (evalJet b) (evalJet a) := by
      have heq : evalJet b = truncate k (evalJet a) := funext fun x => (hb x).symm
      rw [heq]
      exact (trunc_match (evalJet a) (evalJet_smooth a).contDiffAt k).eqs
    have hba : b = a := evalJet_inj hsame
    subst hba
    exact hb
  let P1 : Polynomial ℝ :=
    ∑ j ∈ Finset.range (k + 1),
      Polynomial.C ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j (evalJet a) 0 (fun _ => v)) *
        Polynomial.X ^ j
  let P2 : Polynomial ℝ :=
    ∑ j ∈ Finset.range (k + 1),
      Polynomial.C (∑ α : Mon m k, if deg α = j then a α * monFun (fun i => (α.1 i).val) v else 0) *
        Polynomial.X ^ j
  have hPeq : P1 = P2 := by
    apply Polynomial.funext
    intro t
    have h1 : P1.eval t = truncate k (evalJet a) (t • v) := by
      dsimp only [P1,truncate,coeffs]
      rw [← Polynomial.coe_evalRingHom,map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [Polynomial.coe_evalRingHom,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
        Polynomial.eval_X,hjk,↓reduceIte]
      rw [smul_apply,ContinuousMultilinearMap.map_smul_univ]
      simp [smul_eq_mul]
      ring
    have h2 : P2.eval t = evalJet a (t • v) := by
      dsimp only [P2]
      rw [← Polynomial.coe_evalRingHom,map_sum]
      simp only [Polynomial.coe_evalRingHom,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
        Polynomial.eval_X]
      unfold evalJet
      have hsplit : ∀ α : Mon m k, a α * monFun (fun i => (α.1 i).val) (t • v) =
          (a α * monFun (fun i => (α.1 i).val) v) * t ^ deg α := by
        intro α
        have hm : monFun (fun i => (α.1 i).val) (t • v) =
            monFun (fun i => (α.1 i).val) v * t ^ deg α := by
          unfold monFun deg
          simp only [PiLp.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib]
          rw [Finset.prod_pow_eq_pow_sum,mul_comm]
        rw [hm]; ring
      simp_rw [hsplit]
      trans ∑ j ∈ Finset.range (k + 1), ∑ α : Mon m k,
          if deg α = j then (a α * monFun (fun i => (α.1 i).val) v) * t ^ j else 0
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => by split_ifs <;> ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_eq_single (deg α)]
        · simp
        · intro j _ hne; simp [hne.symm]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le α.2))).elim
    rw [h1,h2,htr (t • v)]
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff r) hPeq
  have hc1 : P1.coeff r = (r.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ r (evalJet a) 0 (fun _ => v) := by
    dsimp only [P1]
    rw [← Polynomial.lcoeff_apply,map_sum]
    simp only [Polynomial.lcoeff_apply,Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).elim
  have hc2 : P2.coeff r =
      ∑ α : Mon m k, if deg α = r then a α * monFun (fun i => (α.1 i).val) v else 0 := by
    dsimp only [P2]
    rw [← Polynomial.lcoeff_apply,map_sum]
    simp only [Polynomial.lcoeff_apply,Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).elim
  rw [hc1,hc2] at hc
  have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  calc iteratedFDeriv ℝ r (evalJet a) 0 (fun _ => v)
      = (r.factorial : ℝ) * ((r.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ r (evalJet a) 0 (fun _ => v)) := by
        rw [mul_inv_cancel_left₀ hfac]
    _ = (r.factorial : ℝ) * ∑ α : Mon m k, if deg α = r then a α * monFun (fun i => (α.1 i).val) v else 0 := by
        rw [hc]

/-! ## Exact polynomial increment factorization for jet uniqueness -/

private theorem pow_add_sub_factor (a b t : ℝ) : ∀ e : ℕ,
    (a + t * b) ^ e - a ^ e =
      t * (b * ∑ r ∈ Finset.range e, (a + t * b) ^ r * a ^ (e - 1 - r))
  | 0 => by simp
  | e + 1 => by
    have ih := pow_add_sub_factor a b t e
    rw [Finset.sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
    have hshift : ∑ r ∈ Finset.range e, (a + t * b) ^ r * a ^ (e - r) =
        a * ∑ r ∈ Finset.range e, (a + t * b) ^ r * a ^ (e - 1 - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hlt : r < e := Finset.mem_range.mp hr
      have hexp : e - r = (e - 1 - r) + 1 := by omega
      rw [hexp,pow_succ]; ring
    rw [hshift]
    calc (a + t * b) ^ (e + 1) - a ^ (e + 1)
        = (a + t * b) ^ e * (a + t * b) - a ^ e * a := by rw [pow_succ,pow_succ]
      _ = ((a + t * b) ^ e - a ^ e) * a + t * b * (a + t * b) ^ e := by ring
      _ = (t * (b * ∑ r ∈ Finset.range e, (a + t * b) ^ r * a ^ (e - 1 - r))) * a +
            t * b * (a + t * b) ^ e := by rw [ih]
      _ = t * (b * (a * ∑ r ∈ Finset.range e, (a + t * b) ^ r * a ^ (e - 1 - r) + (a + t * b) ^ e)) := by
            ring

private theorem prod_sub_prod_fin (f g : Fin d → ℝ) :
    (∏ i : Fin d, f i) - (∏ i : Fin d, g i) =
      ∑ i : Fin d,
        (∏ j ∈ Finset.univ.filter (· < i), f j) * (f i - g i) *
        (∏ j ∈ Finset.univ.filter (i < ·), g j) := by
  have haux : ∀ n : ℕ, ∀ (F G : Fin n → ℝ),
      (∏ i : Fin n, F i) - (∏ i : Fin n, G i) =
        ∑ i : Fin n,
          (∏ j ∈ Finset.univ.filter (· < i), F j) * (F i - G i) *
          (∏ j ∈ Finset.univ.filter (i < ·), G j) := by
    intro n
    induction n with
    | zero => intro F G; simp
    | succ n ih =>
      intro F G
      rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc,Fin.sum_univ_castSucc]
      have hlast_lt : Finset.univ.filter (· < Fin.last n) = Finset.univ.image Fin.castSucc := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
        constructor
        · intro hj
          refine ⟨⟨j.val,by simpa [Fin.lt_def] using hj⟩,?_⟩
          exact Fin.ext rfl
        · rintro ⟨a,rfl⟩
          exact Fin.castSucc_lt_last a
      have hlast_gt : Finset.univ.filter (Fin.last n < ·) = (∅ : Finset (Fin (n + 1))) := by
        ext j; simp [not_lt.mpr (Fin.le_last j)]
      have hlast_prod : ∏ j ∈ Finset.univ.filter (· < Fin.last n), F j = ∏ j : Fin n, F j.castSucc := by
        rw [hlast_lt,Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
      rw [hlast_prod,hlast_gt,Finset.prod_empty,mul_one]
      have hcs : ∀ i : Fin n,
          (∏ j ∈ Finset.univ.filter (· < i.castSucc), F j) * (F i.castSucc - G i.castSucc) *
            (∏ j ∈ Finset.univ.filter (i.castSucc < ·), G j) =
          ((∏ j ∈ Finset.univ.filter (· < i), F j.castSucc) * (F i.castSucc - G i.castSucc) *
            (∏ j ∈ Finset.univ.filter (i < ·), G j.castSucc)) * G (Fin.last n) := by
        intro i
        have hlt_eq : Finset.univ.filter (· < i.castSucc) =
            (Finset.univ.filter (· < i)).image Fin.castSucc := by
          ext j
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
          constructor
          · intro hj
            have h1 : j.val < i.val := by simpa [Fin.lt_def] using hj
            exact ⟨⟨j.val,lt_trans h1 i.isLt⟩,by simpa [Fin.lt_def] using h1,Fin.ext rfl⟩
          · rintro ⟨a,ha,rfl⟩
            exact Fin.castSucc_lt_castSucc_iff.mpr ha
        have hgt_eq : Finset.univ.filter (i.castSucc < ·) =
            insert (Fin.last n) ((Finset.univ.filter (i < ·)).image Fin.castSucc) := by
          ext j
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_image]
          constructor
          · intro hj
            refine Fin.lastCases (fun _ => Or.inl rfl)
              (fun a ha => Or.inr ⟨a,Fin.castSucc_lt_castSucc_iff.mp ha,rfl⟩) j hj
          · rintro (rfl | ⟨a,ha,rfl⟩)
            · exact Fin.castSucc_lt_last i
            · exact Fin.castSucc_lt_castSucc_iff.mpr ha
        have hnotmem : Fin.last n ∉ (Finset.univ.filter (i < ·)).image Fin.castSucc := by
          simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,not_exists,not_and]
          intro a _ h; exact Fin.castSucc_ne_last a h
        rw [hlt_eq,Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h),
          hgt_eq,Finset.prod_insert hnotmem,Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
        ring
      simp_rw [hcs,← Finset.sum_mul]
      rw [← ih (fun i => F i.castSucc) (fun i => G i.castSucc)]
      ring
  exact haux d f g

/-- Smooth exact factorization of `evalJet c (u + t • v) - evalJet c u = t * R (u, v, t)`
with `R (u, v, 0) = ⟪v, gradient (evalJet c) u⟫`. -/
theorem evalJet_increment_factor (c : Mon d k → ℝ) :
    ∃ R : V d × V d × ℝ → ℝ, ContDiff ℝ ∞ R ∧
      (∀ u v t, evalJet c (u + t • v) - evalJet c u = t * R (u, v, t)) ∧
      (∀ u v, R (u, v, 0) = ⟪v, gradient (evalJet c) u⟫) := by
  let Rmon (β : Fin d → ℕ) (p : V d × V d × ℝ) : ℝ :=
    let u := p.1; let v := p.2.1; let t := p.2.2
    ∑ i : Fin d,
      (∏ j ∈ Finset.univ.filter (· < i), (u j + t * v j) ^ (β j)) *
      (v i * ∑ r ∈ Finset.range (β i), (u i + t * v i) ^ r * (u i) ^ (β i - 1 - r)) *
      (∏ j ∈ Finset.univ.filter (i < ·), (u j) ^ (β j))
  let R (p : V d × V d × ℝ) : ℝ := ∑ α : Mon d k, c α * Rmon (fun i => (α.1 i).val) p
  have hR_smooth : ContDiff ℝ ∞ R := by
    apply ContDiff.sum; intro α _
    apply contDiff_const.mul
    apply ContDiff.sum; intro i _
    have hu : ∀ j : Fin d, ContDiff ℝ ∞ (fun p : V d × V d × ℝ => p.1 j) :=
      fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_fst
    have hv : ∀ j : Fin d, ContDiff ℝ ∞ (fun p : V d × V d × ℝ => p.2.1 j) :=
      fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_fst.comp contDiff_snd)
    have ht : ContDiff ℝ ∞ (fun p : V d × V d × ℝ => p.2.2) :=
      contDiff_snd.comp contDiff_snd
    apply ContDiff.mul
    · apply ContDiff.mul
      · exact contDiff_finset_prod _ _ fun j _ => ((hu j).add (ht.mul (hv j))).pow _
      · exact (hv i).mul (ContDiff.sum fun r _ => (((hu i).add (ht.mul (hv i))).pow r).mul ((hu i).pow _))
    · exact contDiff_finset_prod _ _ fun j _ => (hu j).pow _
  have hfac : ∀ u v t, evalJet c (u + t • v) - evalJet c u = t * R (u, v, t) := by
    intro u v t
    unfold evalJet R
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_sub,mul_left_comm]
    congr 1
    unfold monFun Rmon
    have hcoord : ∀ i : Fin d, (u + t • v) i = u i + t * v i := fun i => by simp
    simp_rw [hcoord]
    rw [prod_sub_prod_fin,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add_sub_factor]
    ring
  refine ⟨R,hR_smooth,hfac,fun u v => ?_⟩
  have hderiv1 : HasDerivAt (fun t : ℝ => evalJet c (u + t • v)) (R (u, v, 0)) 0 := by
    have hfun : (fun t : ℝ => evalJet c (u + t • v)) = fun t => evalJet c u + t * R (u, v, t) :=
      funext fun t => by linarith [hfac u v t]
    rw [hfun]
    have hR0 : ContinuousAt (fun t : ℝ => R (u, v, t)) 0 :=
      (hR_smooth.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousAt
    have hd : HasDerivAt (fun t : ℝ => t * R (u, v, t)) (1 * R (u, v, 0)) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hslope : (fun t : ℝ => t⁻¹ • ((0 + t) * R (u, v, 0 + t) - 0 * R (u, v, 0))) =ᶠ[𝓝[≠] 0]
          fun t => R (u, v, t) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [smul_eq_mul,inv_mul_cancel_left₀ ht]
      rw [one_mul]
      exact (hR0.tendsto.mono_left nhdsWithin_le_nhds).congr' hslope.symm
    simpa using hd.const_add (evalJet c u)
  have hderiv2 : HasDerivAt (fun t : ℝ => evalJet c (u + t • v)) ⟪v, gradient (evalJet c) u⟫ 0 := by
    have hd : HasFDerivAt (evalJet c) (fderiv ℝ (evalJet c) u) (u + (0 : ℝ) • v) := by
      simpa using ((evalJet_smooth c).differentiable (by simp) u).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    have hc := hd.comp_hasDerivAt 0 hl
    have heq : fderiv ℝ (evalJet c) u v = ⟪v, gradient (evalJet c) u⟫ := by
      rw [real_inner_comm]
      simp [gradient,InnerProductSpace.toDual_symm_apply]
    rwa [heq] at hc
  exact hderiv1.unique hderiv2

end Jet
end Weyl

