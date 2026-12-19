module

public import TwoTermWeylLawLean.HormanderLift

@[expose] public section
noncomputable section

open Set Filter Polynomial

namespace Weyl
namespace RealQE

abbrev MvR (k : ℕ) := MvPolynomial (Fin k) ℝ
abbrev PolyR (k : ℕ) := Polynomial (MvR k)

variable {k : ℕ}

def evalPoly (x : Fin k → ℝ) (P : PolyR k) : Polynomial ℝ :=
  P.map (MvPolynomial.eval x)

def allCoeffs (P : PolyR k) : List (MvR k) :=
  (List.range (P.natDegree + 1)).map (fun i => P.coeff i)

def SameSigns (C : List (MvR k)) (x₁ x₂ : Fin k → ℝ) : Prop :=
  ∀ Q ∈ C, rsign (MvPolynomial.eval x₁ Q) = rsign (MvPolynomial.eval x₂ Q)

theorem SameSigns.mono {C₁ C₂ : List (MvR k)} {x₁ x₂ : Fin k → ℝ}
    (hsub : ∀ Q ∈ C₁, Q ∈ C₂) (h : SameSigns C₂ x₁ x₂) : SameSigns C₁ x₁ x₂ :=
  fun Q hQ => h Q (hsub Q hQ)

theorem evalPoly_coeff (x : Fin k → ℝ) (P : PolyR k) (i : ℕ) :
    (evalPoly x P).coeff i = MvPolynomial.eval x (P.coeff i) := by
  simp [evalPoly]

theorem evalPoly_zero_iff {C : List (MvR k)} {x₁ x₂ : Fin k → ℝ} {P : PolyR k}
    (hP : ∀ Q ∈ allCoeffs P, Q ∈ C) (hs : SameSigns C x₁ x₂) :
    evalPoly x₁ P = 0 ↔ evalPoly x₂ P = 0 := by
  have hcoeff : ∀ i, MvPolynomial.eval x₁ (P.coeff i) = 0 ↔ MvPolynomial.eval x₂ (P.coeff i) = 0 := by
    intro i
    by_cases hi : i ≤ P.natDegree
    · have hmem : P.coeff i ∈ C := hP _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)
      have he := hs _ hmem
      constructor <;> intro h0
      · rw [h0,rsign_eq_zero.mpr rfl] at he; exact rsign_eq_zero.mp he.symm
      · rw [h0,rsign_eq_zero.mpr rfl] at he; exact rsign_eq_zero.mp he
    · have h0 : P.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi)
      simp [h0]
  constructor <;> intro hz <;> ext i <;>
    rw [evalPoly_coeff,Polynomial.coeff_zero] at *
  · exact (hcoeff i).mp (by simpa [evalPoly_coeff] using congrArg (fun p : Polynomial ℝ => p.coeff i) hz)
  · exact (hcoeff i).mpr (by simpa [evalPoly_coeff] using congrArg (fun p : Polynomial ℝ => p.coeff i) hz)

theorem evalPoly_natDegree_eq_of_lead_ne_zero {x : Fin k → ℝ} {P : PolyR k}
    (hl : MvPolynomial.eval x P.leadingCoeff ≠ 0) :
    (evalPoly x P).natDegree = P.natDegree ∧
      (evalPoly x P).leadingCoeff = MvPolynomial.eval x P.leadingCoeff := by
  have hdeg : (evalPoly x P).natDegree = P.natDegree := by
    apply le_antisymm Polynomial.natDegree_map_le
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map,Polynomial.coeff_natDegree]
    exact hl
  refine ⟨hdeg,?_⟩
  rw [Polynomial.leadingCoeff,hdeg,evalPoly_coeff,Polynomial.coeff_natDegree]

private theorem coeff_eraseLead_natDegree (P : PolyR k) :
    P.eraseLead.coeff P.natDegree = 0 := by
  rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero P with hlt | hz
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  · rw [hz,Polynomial.coeff_zero]

theorem evalPoly_eraseLead_of_lead_zero {x : Fin k → ℝ} {P : PolyR k}
    (hl : MvPolynomial.eval x P.leadingCoeff = 0) :
    evalPoly x P = evalPoly x P.eraseLead := by
  ext i
  rw [evalPoly_coeff,evalPoly_coeff]
  by_cases hi : i = P.natDegree
  · subst hi
    rw [coeff_eraseLead_natDegree,map_zero,Polynomial.coeff_natDegree,hl]
  · rw [Polynomial.eraseLead_coeff_of_ne i hi]

theorem evalPoly_derivative (x : Fin k → ℝ) (P : PolyR k) :
    evalPoly x (derivative P) = derivative (evalPoly x P) := by
  simp [evalPoly,Polynomial.derivative_map]

theorem evalPoly_C (x : Fin k → ℝ) (c : MvR k) :
    evalPoly x (Polynomial.C c) = Polynomial.C (MvPolynomial.eval x c) := by
  simp [evalPoly]

theorem evalPoly_add (x : Fin k → ℝ) (P Q : PolyR k) :
    evalPoly x (P + Q) = evalPoly x P + evalPoly x Q := by
  simp [evalPoly]

theorem evalPoly_mul (x : Fin k → ℝ) (P Q : PolyR k) :
    evalPoly x (P * Q) = evalPoly x P * evalPoly x Q := by
  simp [evalPoly]

theorem evalPoly_zero (x : Fin k → ℝ) : evalPoly x 0 = 0 := by simp [evalPoly]

/-- Exact pseudo-division over `MvR k`: returns `(e, A, R)` with
`C (Q.leadingCoeff ^ e) * P = A * Q + R`. -/
def pseudoRemAux : ℕ → PolyR k → PolyR k → ℕ × PolyR k × PolyR k
  | 0, P, Q =>
    if Q.natDegree = 0 then (1, P, 0) else (0, 0, P)
  | m + 1, P, Q =>
    if P.natDegree < Q.natDegree then (0, 0, P)
    else
      let d := P.natDegree - Q.natDegree
      let P₁ := Polynomial.C Q.leadingCoeff * P -
        Polynomial.C P.leadingCoeff * Polynomial.X ^ d * Q
      let res := pseudoRemAux m P₁ Q
      (res.1 + 1,
        res.2.1 + Polynomial.C (Q.leadingCoeff ^ res.1 * P.leadingCoeff) * Polynomial.X ^ d,
        res.2.2)

def pseudoRem (P Q : PolyR k) : ℕ × PolyR k × PolyR k :=
  pseudoRemAux P.natDegree P Q

theorem pseudoRemAux_spec : ∀ (m : ℕ) (P Q : PolyR k), P.natDegree ≤ m →
    let r := pseudoRemAux m P Q
    Polynomial.C (Q.leadingCoeff ^ r.1) * P = r.2.1 * Q + r.2.2 ∧
      (1 ≤ Q.natDegree → r.2.2.natDegree < Q.natDegree) ∧
      (Q.natDegree = 0 → r.2.2 = 0) := by
  intro m
  induction m with
  | zero =>
    intro P Q hP
    have hP0 : P.natDegree = 0 := Nat.le_zero.mp hP
    unfold pseudoRemAux
    split_ifs with hQ0
    · refine ⟨?_,fun h => by omega,fun _ => rfl⟩
      have hQc : Q = Polynomial.C Q.leadingCoeff := by
        rw [Polynomial.leadingCoeff,hQ0]
        exact Polynomial.eq_C_of_natDegree_eq_zero hQ0
      simp only [pow_one,add_zero]
      conv_rhs => rw [hQc]
      rw [mul_comm]
    · refine ⟨by simp,fun _ => ?_,fun h => (hQ0 h).elim⟩
      simp only [hP0]; omega
  | succ m ih =>
    intro P Q hP
    unfold pseudoRemAux
    split_ifs with hlt
    · refine ⟨by simp,fun _ => hlt,fun h0 => by omega⟩
    · have hge : Q.natDegree ≤ P.natDegree := not_lt.mp hlt
      let d := P.natDegree - Q.natDegree
      let P₁ := Polynomial.C Q.leadingCoeff * P -
        Polynomial.C P.leadingCoeff * Polynomial.X ^ d * Q
      have hP1_deg : P₁.natDegree ≤ m := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro j hj
        have hgt : P.natDegree < j ∨ j = P.natDegree := by omega
        rcases hgt with hgt | rfl
        · have hc1 : (Polynomial.C Q.leadingCoeff * P).coeff j = 0 := by
            rw [Polynomial.coeff_C_mul,Polynomial.coeff_eq_zero_of_natDegree_lt hgt,mul_zero]
          have hdeg_rhs : (Polynomial.C P.leadingCoeff * Polynomial.X ^ d * Q).natDegree ≤ P.natDegree := by
            calc
              (Polynomial.C P.leadingCoeff * Polynomial.X ^ d * Q).natDegree
                  ≤ (Polynomial.C P.leadingCoeff * Polynomial.X ^ d).natDegree + Q.natDegree :=
                    Polynomial.natDegree_mul_le
              _ ≤ ((Polynomial.C P.leadingCoeff).natDegree + (Polynomial.X ^ d).natDegree) + Q.natDegree :=
                    Nat.add_le_add_right Polynomial.natDegree_mul_le _
              _ ≤ (0 + d) + Q.natDegree := by
                    simp [Polynomial.natDegree_C]
              _ = P.natDegree := by omega
          have hc2 : (Polynomial.C P.leadingCoeff * Polynomial.X ^ d * Q).coeff j = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_rhs hgt)
          simp [P₁,hc1,hc2]
        · have hc1 : (Polynomial.C Q.leadingCoeff * P).coeff P.natDegree =
              Q.leadingCoeff * P.leadingCoeff := by
            rw [Polynomial.coeff_C_mul,Polynomial.coeff_natDegree]
          have hc2 : (Polynomial.C P.leadingCoeff * Polynomial.X ^ d * Q).coeff P.natDegree =
              P.leadingCoeff * Q.leadingCoeff := by
            have hdle : d ≤ P.natDegree := Nat.sub_le _ _
            rw [mul_assoc,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul']
            simp only [hdle,↓reduceIte]
            have : P.natDegree - d = Q.natDegree := by omega
            rw [this,Polynomial.coeff_natDegree]
          dsimp only [P₁]
          rw [Polynomial.coeff_sub,hc1,hc2,mul_comm,sub_self]
      set r := pseudoRemAux m P₁ Q
      obtain ⟨hspec,hdeg,hzero⟩ := ih P₁ Q hP1_deg
      refine ⟨?_,hdeg,hzero⟩
      change Polynomial.C (Q.leadingCoeff ^ (r.1 + 1)) * P =
        (r.2.1 + Polynomial.C (Q.leadingCoeff ^ r.1 * P.leadingCoeff) * Polynomial.X ^ d) * Q + r.2.2
      calc Polynomial.C (Q.leadingCoeff ^ (r.1 + 1)) * P
          = Polynomial.C (Q.leadingCoeff ^ r.1) * (Polynomial.C Q.leadingCoeff * P) := by
            rw [pow_succ,map_mul,mul_assoc]
        _ = Polynomial.C (Q.leadingCoeff ^ r.1) *
              (P₁ + Polynomial.C P.leadingCoeff * Polynomial.X ^ d * Q) := by
            congr 1; dsimp only [P₁]; ring
        _ = Polynomial.C (Q.leadingCoeff ^ r.1) * P₁ +
              Polynomial.C (Q.leadingCoeff ^ r.1) *
                (Polynomial.C P.leadingCoeff * Polynomial.X ^ d * Q) := mul_add _ _ _
        _ = (r.2.1 * Q + r.2.2) +
              Polynomial.C (Q.leadingCoeff ^ r.1) *
                (Polynomial.C P.leadingCoeff * Polynomial.X ^ d * Q) := by rw [hspec]
        _ = (r.2.1 + Polynomial.C (Q.leadingCoeff ^ r.1 * P.leadingCoeff) * Polynomial.X ^ d) * Q +
              r.2.2 := by rw [map_mul]; ring

theorem pseudoRem_spec (P Q : PolyR k) :
    let r := pseudoRem P Q
    Polynomial.C (Q.leadingCoeff ^ r.1) * P = r.2.1 * Q + r.2.2 ∧
      (1 ≤ Q.natDegree → r.2.2.natDegree < Q.natDegree) ∧
      (Q.natDegree = 0 → r.2.2 = 0) :=
  pseudoRemAux_spec P.natDegree P Q le_rfl

/-- Successive leading-term truncations of `Q`. -/
def truncAux : ℕ → PolyR k → List (PolyR k)
  | 0, Q => [Q]
  | m + 1, Q => Q :: truncAux m Q.eraseLead

def truncList (Q : PolyR k) : List (PolyR k) :=
  truncAux Q.natDegree Q

theorem truncAux_deg_le : ∀ (m : ℕ) (Q : PolyR k),
    ∀ Q' ∈ truncAux m Q, Q'.natDegree ≤ Q.natDegree := by
  intro m
  induction m with
  | zero =>
    intro Q Q' hQ'
    simp only [truncAux,List.mem_singleton] at hQ'
    subst hQ'; exact le_rfl
  | succ m ih =>
    intro Q Q' hQ'
    simp only [truncAux,List.mem_cons] at hQ'
    rcases hQ' with rfl | h'
    · exact le_rfl
    · exact (ih Q.eraseLead Q' h').trans
        ((Polynomial.eraseLead_natDegree_le Q).trans (Nat.sub_le _ 1))

theorem truncList_deg_le {Q Q' : PolyR k} (h : Q' ∈ truncList Q) :
    Q'.natDegree ≤ Q.natDegree :=
  truncAux_deg_le Q.natDegree Q Q' h

theorem exists_trunc_eq_aux : ∀ (m : ℕ) (Q : PolyR k) (x : Fin k → ℝ),
    Q.natDegree ≤ m → evalPoly x Q ≠ 0 →
    ∃ Q' ∈ truncAux m Q, evalPoly x Q' = evalPoly x Q ∧
      MvPolynomial.eval x Q'.leadingCoeff ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro Q x hQ hne
    have hQ0 : Q.natDegree = 0 := Nat.le_zero.mp hQ
    refine ⟨Q,by simp [truncAux],rfl,?_⟩
    intro h0
    apply hne
    ext i
    rw [evalPoly_coeff,Polynomial.coeff_zero]
    by_cases hi : i = 0
    · subst hi; simpa [Polynomial.leadingCoeff,hQ0] using h0
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
  | succ m ih =>
    intro Q x hQ hne
    by_cases hl : MvPolynomial.eval x Q.leadingCoeff = 0
    · have heq := evalPoly_eraseLead_of_lead_zero hl
      have hdeg : Q.eraseLead.natDegree ≤ m := by
        have := Polynomial.eraseLead_natDegree_le Q
        omega
      obtain ⟨Q',hQ'mem,hQ'eq,hQ'l⟩ := ih Q.eraseLead x hdeg (by rwa [← heq])
      exact ⟨Q',List.mem_cons_of_mem _ hQ'mem,hQ'eq.trans heq.symm,hQ'l⟩
    · exact ⟨Q,by simp [truncAux],rfl,hl⟩

theorem exists_trunc_eq {Q : PolyR k} {x : Fin k → ℝ} (hne : evalPoly x Q ≠ 0) :
    ∃ Q' ∈ truncList Q, evalPoly x Q' = evalPoly x Q ∧
      MvPolynomial.eval x Q'.leadingCoeff ≠ 0 :=
  exists_trunc_eq_aux Q.natDegree Q x le_rfl hne

theorem rsign_pow_eq {a b : ℝ} (h : rsign a = rsign b) (e : ℕ) :
    rsign (a ^ e) = rsign (b ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,pow_succ,rsign_mul,rsign_mul,ih,h]

private theorem map_eraseIdx {α β : Type*} (f : α → β) :
    ∀ (l : List α) (i : ℕ), (l.eraseIdx i).map f = (l.map f).eraseIdx i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by
    simp only [List.eraseIdx_cons_succ,List.map_cons,map_eraseIdx f l i]

private theorem truncAux_zero_eq_zero : ∀ (m : ℕ) {B : PolyR k},
    B ∈ truncAux m (0 : PolyR k) → B = 0
  | 0, _, h => by simpa [truncAux] using h
  | m + 1, _, h => by
    simp only [truncAux,Polynomial.eraseLead_zero,List.mem_cons] at h
    rcases h with rfl | h'
    · rfl
    · exact truncAux_zero_eq_zero m h'

/-- Main Hörmander theorem: for every finite list `L` of polynomials in `T` over
`MvPolynomial (Fin k) ℝ`, there is a finite list `C` of base polynomials such
that equal signs on `C` imply identical 1D `signSeq` of `L`. -/
theorem hormander_same_signSeq : ∀ (D c : ℕ) (L : List (PolyR k)),
    (∀ P ∈ L, P.natDegree ≤ D) →
    L.countP (fun P => decide (P.natDegree = D)) ≤ c →
    ∃ C : List (MvR k), ∀ x₁ x₂ : Fin k → ℝ,
      SameSigns C x₁ x₂ →
      signSeq (L.map (evalPoly x₁)) = signSeq (L.map (evalPoly x₂)) := by
  intro D
  induction D with
  | zero =>
    intro c L hdeg _
    refine ⟨L.map (fun P => P.coeff 0),fun x₁ x₂ hs => ?_⟩
    have hconst : ∀ (x : Fin k → ℝ) (P : PolyR k), P ∈ L →
        evalPoly x P = Polynomial.C (MvPolynomial.eval x (P.coeff 0)) := by
      intro x P hP
      have h0 : P.natDegree = 0 := Nat.le_zero.mp (hdeg P hP)
      have hPc : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      conv_lhs => rw [hPc]
      exact evalPoly_C x _
    have hroot : ∀ x : Fin k → ℝ, rootSet (L.map (evalPoly x)) = ∅ := by
      intro x
      ext r
      simp only [mem_rootSet,Finset.notMem_empty,iff_false,not_exists,not_and]
      intro q hq hqnz hqe
      obtain ⟨P,hPL,rfl⟩ := List.mem_map.mp hq
      rw [hconst x P hPL] at hqnz hqe
      rw [Polynomial.eval_C] at hqe
      exact hqnz (by rw [hqe,map_zero])
    rw [signSeq_eq_signTable,signSeq_eq_signTable]
    simp only [signTable,sortedRoots,hroot,Finset.sort_empty,samples,List.map_cons,List.map_nil]
    congr 1
    simp only [signVec,List.map_map]
    refine List.map_congr_left fun P hP => ?_
    simp only [Function.comp_apply,hconst x₁ P hP,hconst x₂ P hP,Polynomial.eval_C]
    exact hs (P.coeff 0) (List.mem_map.mpr ⟨P,hP,rfl⟩)
  | succ D ihD =>
    intro c
    induction c with
    | zero =>
      intro L hdeg hcnt
      have hleD : ∀ P ∈ L, P.natDegree ≤ D := by
        intro P hP
        have hne : P.natDegree ≠ D + 1 := by
          intro heq
          have hpos : 0 < L.countP (fun Q => decide (Q.natDegree = D + 1)) :=
            List.countP_pos_iff.mpr ⟨P,hP,decide_eq_true heq⟩
          omega
        have := hdeg P hP
        omega
      exact ihD L.length L hleD (List.countP_le_length)
    | succ c ihc =>
      intro L hdeg hcnt
      by_cases hex : ∃ i : Fin L.length, L[i.val].natDegree = D + 1
      · -- Collect C_i for dropping leading term at every index i of degree D + 1
        have hdrop : ∀ i : Fin L.length, ∃ Ci : List (MvR k),
            L[i.val].natDegree = D + 1 →
            ∀ x₁ x₂, SameSigns Ci x₁ x₂ →
              signSeq ((L.set i.val L[i.val].eraseLead).map (evalPoly x₁)) =
                signSeq ((L.set i.val L[i.val].eraseLead).map (evalPoly x₂)) := by
          intro i
          by_cases hi : L[i.val].natDegree = D + 1
          · let L' := L.set i.val L[i.val].eraseLead
            have hdeg' : ∀ Q ∈ L', Q.natDegree ≤ D + 1 := by
              intro Q hQ
              obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hQ
              rw [List.length_set] at hj
              by_cases hji : j = i.val
              · subst hji
                rw [List.getElem_set_self]
                exact ((Polynomial.eraseLead_natDegree_le L[i.val]).trans (Nat.sub_le _ 1)).trans
                  (hdeg _ (List.getElem_mem i.isLt))
              · rw [List.getElem_set_ne (Ne.symm hji)]
                exact hdeg _ (List.getElem_mem hj)
            have hcnt' : L'.countP (fun Q => decide (Q.natDegree = D + 1)) ≤ c := by
              have herase : L[i.val].eraseLead.natDegree < D + 1 := by
                rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero L[i.val] with hlt | hz
                · omega
                · rw [hz,Polynomial.natDegree_zero]; omega
              have hdec : L'.countP (fun Q => decide (Q.natDegree = D + 1)) + 1 =
                  L.countP (fun Q => decide (Q.natDegree = D + 1)) := by
                have hsplit : ∀ (xs : List (PolyR k)) (idx : ℕ) (hidx : idx < xs.length)
                    (y : PolyR k),
                    xs[idx].natDegree = D + 1 → y.natDegree ≠ D + 1 →
                    (xs.set idx y).countP (fun Q => decide (Q.natDegree = D + 1)) + 1 =
                      xs.countP (fun Q => decide (Q.natDegree = D + 1)) := by
                  intro xs idx
                  induction xs generalizing idx with
                  | nil => intro hidx; simp at hidx
                  | cons a rest ihr =>
                    intro hidx y ha hy
                    cases idx with
                    | zero =>
                      simp only [List.set_cons_zero,List.countP_cons,List.getElem_cons_zero] at ha ⊢
                      simp [ha,hy]
                    | succ idx' =>
                      simp only [List.set_cons_succ,List.countP_cons]
                      have hsub := ihr idx' (by simp at hidx; omega) y
                        (by simpa using ha) hy
                      omega
                exact hsplit L i.val i.isLt L[i.val].eraseLead hi (Nat.ne_of_lt herase)
              omega
            obtain ⟨Ci,hCi⟩ := ihc L' hdeg' hcnt'
            exact ⟨Ci,fun _ => hCi⟩
          · exact ⟨[],fun h => (hi h).elim⟩
        choose Ci hCi using hdrop
        obtain ⟨i₀,hi₀⟩ := hex
        let P : PolyR k := L[i₀.val]
        have hPdeg : P.natDegree = D + 1 := hi₀
        let tail : List (PolyR k) := L.eraseIdx i₀.val
        let extraQ (Q : PolyR k) : List (PolyR k) :=
          if Q.natDegree = D + 1 then [(pseudoRem P Q).2.2]
          else (truncList Q).flatMap fun Q' => [Q', (pseudoRem P Q').2.2]
        let G : List (PolyR k) :=
          0 :: derivative P :: tail ++ (pseudoRem P (derivative P)).2.2 :: tail.flatMap extraQ
        have hextra_deg : ∀ Q ∈ tail, ∀ R ∈ extraQ Q, R.natDegree ≤ D := by
          intro Q hQ R hR
          have hQdeg : Q.natDegree ≤ D + 1 := hdeg Q (List.mem_of_mem_eraseIdx hQ)
          unfold extraQ at hR
          split_ifs at hR with hQD
          · simp only [List.mem_singleton] at hR
            subst hR
            have hlt := (pseudoRem_spec P Q).2.1 (by omega)
            omega
          · obtain ⟨Q',hQ'mem,hRQ'⟩ := List.mem_flatMap.mp hR
            have hQ'deg : Q'.natDegree ≤ D :=
              (truncList_deg_le hQ'mem).trans (by omega)
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hRQ'
            rcases hRQ' with rfl | rfl
            · exact hQ'deg
            · by_cases hQ'0 : Q'.natDegree = 0
              · rw [(pseudoRem_spec P Q').2.2 hQ'0,Polynomial.natDegree_zero]
                exact Nat.zero_le D
              · have hlt := (pseudoRem_spec P Q').2.1 (Nat.pos_of_ne_zero hQ'0)
                omega
        have hderiv_deg : (derivative P).natDegree ≤ D := by
          have := Polynomial.natDegree_derivative_le (p := P)
          omega
        have hdrem_deg : (pseudoRem P (derivative P)).2.2.natDegree ≤ D := by
          by_cases hd0 : (derivative P).natDegree = 0
          · rw [(pseudoRem_spec P (derivative P)).2.2 hd0,Polynomial.natDegree_zero]
            exact Nat.zero_le D
          · have hlt := (pseudoRem_spec P (derivative P)).2.1 (Nat.pos_of_ne_zero hd0)
            omega
        have hG_deg : ∀ Q ∈ G, Q.natDegree ≤ D + 1 := by
          intro Q hQ
          simp only [G,List.mem_cons,List.mem_append,List.mem_flatMap] at hQ
          rcases hQ with (rfl | rfl | htail) | (rfl | ⟨Q0,hQ0,hR⟩)
          · simp
          · exact hderiv_deg.trans (Nat.le_succ D)
          · exact hdeg Q (List.mem_of_mem_eraseIdx htail)
          · exact hdrem_deg.trans (Nat.le_succ D)
          · exact (hextra_deg Q0 hQ0 Q hR).trans (Nat.le_succ D)
        have hG_cnt : G.countP (fun Q => decide (Q.natDegree = D + 1)) ≤ c := by
          have hno_extra : (tail.flatMap extraQ).countP (fun Q => decide (Q.natDegree = D + 1)) = 0 := by
            rw [List.countP_eq_zero]
            intro R hR
            obtain ⟨Q0,hQ0,hRQ⟩ := List.mem_flatMap.mp hR
            have := hextra_deg Q0 hQ0 R hRQ
            simp [show R.natDegree ≠ D + 1 by omega]
          have htail_cnt : tail.countP (fun Q => decide (Q.natDegree = D + 1)) + 1 =
              L.countP (fun Q => decide (Q.natDegree = D + 1)) := by
            have hsplit : ∀ (xs : List (PolyR k)) (idx : ℕ) (hidx : idx < xs.length),
                xs[idx].natDegree = D + 1 →
                (xs.eraseIdx idx).countP (fun Q => decide (Q.natDegree = D + 1)) + 1 =
                  xs.countP (fun Q => decide (Q.natDegree = D + 1)) := by
              intro xs idx
              induction xs generalizing idx with
              | nil => intro hidx; simp at hidx
              | cons a rest ihr =>
                intro hidx ha
                cases idx with
                | zero =>
                  simp only [List.eraseIdx_zero,List.tail_cons,List.countP_cons,List.getElem_cons_zero] at ha ⊢
                  simp [ha]
                | succ idx' =>
                  simp only [List.eraseIdx_cons_succ,List.countP_cons]
                  have := ihr idx' (by simp at hidx; omega) (by simpa using ha)
                  omega
            exact hsplit L i₀.val i₀.isLt hi₀
          have hG_eq : G.countP (fun Q => decide (Q.natDegree = D + 1)) =
              tail.countP (fun Q => decide (Q.natDegree = D + 1)) := by
            simp only [G,List.countP_cons,List.countP_append,Polynomial.natDegree_zero,
              show (0 : ℕ) ≠ D + 1 by omega,decide_false,Bool.false_eq_true,↓reduceIte,
              show (derivative P).natDegree ≠ D + 1 by omega,
              show (pseudoRem P (derivative P)).2.2.natDegree ≠ D + 1 by omega,
              hno_extra,add_zero]
          omega
        obtain ⟨CG,hCG⟩ := ihc G hG_deg hG_cnt
        let Cdrop : List (MvR k) := (List.finRange L.length).flatMap Ci
        let C : List (MvR k) := CG ++ L.flatMap allCoeffs ++ G.flatMap allCoeffs ++ Cdrop
        refine ⟨C,fun x₁ x₂ hs => ?_⟩
        have hsG : SameSigns CG x₁ x₂ := hs.mono fun Q hQ => by simp [C,hQ]
        have hsL : ∀ P' ∈ L, ∀ Q ∈ allCoeffs P', Q ∈ C := fun P' hP' Q hQ => by
          simp only [C,List.mem_append,List.mem_flatMap]
          exact Or.inl (Or.inl (Or.inr ⟨P',hP',hQ⟩))
        have hsGc : ∀ P' ∈ G, ∀ Q ∈ allCoeffs P', Q ∈ C := fun P' hP' Q hQ => by
          simp only [C,List.mem_append,List.mem_flatMap]
          exact Or.inl (Or.inr ⟨P',hP',hQ⟩)
        -- Case split: does any degree-(D+1) polynomial in L have vanishing leading coeff at x₁?
        by_cases hvan : ∃ i : Fin L.length,
            L[i.val].natDegree = D + 1 ∧ MvPolynomial.eval x₁ L[i.val].leadingCoeff = 0
        · obtain ⟨i,hi_deg,hi_z1⟩ := hvan
          have hlc_in : L[i.val].leadingCoeff ∈ C := hsL L[i.val] (List.getElem_mem i.isLt) _
            (List.mem_map.mpr ⟨L[i.val].natDegree,List.mem_range.mpr (by omega),rfl⟩)
          have hi_z2 : MvPolynomial.eval x₂ L[i.val].leadingCoeff = 0 := by
            have he := hs _ hlc_in
            rw [hi_z1,rsign_eq_zero.mpr rfl] at he
            exact rsign_eq_zero.mp he.symm
          have hmap1 : L.map (evalPoly x₁) = (L.set i.val L[i.val].eraseLead).map (evalPoly x₁) := by
            apply List.ext_getElem (by simp)
            intro j hj1 hj2
            simp only [List.getElem_map]
            by_cases hji : j = i.val
            · subst hji
              rw [List.getElem_set_self]
              exact evalPoly_eraseLead_of_lead_zero hi_z1
            · rw [List.getElem_set_ne (Ne.symm hji)]
          have hmap2 : L.map (evalPoly x₂) = (L.set i.val L[i.val].eraseLead).map (evalPoly x₂) := by
            apply List.ext_getElem (by simp)
            intro j hj1 hj2
            simp only [List.getElem_map]
            by_cases hji : j = i.val
            · subst hji
              rw [List.getElem_set_self]
              exact evalPoly_eraseLead_of_lead_zero hi_z2
            · rw [List.getElem_set_ne (Ne.symm hji)]
          rw [hmap1,hmap2]
          exact hCi i hi_deg x₁ x₂ (hs.mono fun Q hQ => by
            simp only [C,Cdrop,List.mem_append,List.mem_flatMap]
            exact Or.inr ⟨i,List.mem_finRange i,hQ⟩)
        · -- Every degree-(D+1) polynomial in L has nonzero leading coeff at both x₁ and x₂!
          push Not at hvan
          have hP_l1 : MvPolynomial.eval x₁ P.leadingCoeff ≠ 0 := hvan i₀ hi₀
          have hP_lc_in : P.leadingCoeff ∈ C := hsL P (List.getElem_mem i₀.isLt) _
            (List.mem_map.mpr ⟨P.natDegree,List.mem_range.mpr (by omega),rfl⟩)
          have hP_l2 : MvPolynomial.eval x₂ P.leadingCoeff ≠ 0 := fun h0 => by
            have he := hs _ hP_lc_in
            rw [h0,rsign_eq_zero.mpr rfl] at he
            exact hP_l1 (rsign_eq_zero.mp he)
          obtain ⟨hp1_deg,hp1_lc⟩ := evalPoly_natDegree_eq_of_lead_ne_zero hP_l1
          obtain ⟨hp2_deg,hp2_lc⟩ := evalPoly_natDegree_eq_of_lead_ne_zero hP_l2
          have hfront : signSeq (evalPoly x₁ P :: tail.map (evalPoly x₁)) =
              signSeq (evalPoly x₂ P :: tail.map (evalPoly x₂)) := by
            let idxs_L : List ℕ := (List.range tail.length).map (· + 2)
            have hG_len : (G.map (evalPoly x₁)).length = (G.map (evalPoly x₂)).length := by simp
            have hG_zero : ∀ (j : ℕ) (hj : j < (G.map (evalPoly x₁)).length),
                (G.map (evalPoly x₁))[j] = 0 ↔ (G.map (evalPoly x₂))[j]'(by omega) = 0 := by
              intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact evalPoly_zero_iff (hsGc G[j] (List.getElem_mem hj)) hs
            have hidx_d : 1 < (G.map (evalPoly x₁)).length := by simp [G]
            have hidxs_L : ∀ j ∈ idxs_L, j < (G.map (evalPoly x₁)).length := by
              intro j hj
              obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
              rw [List.mem_range] at ht
              simp only [G,List.length_map,List.length_cons,List.length_append]
              omega
            have hL_eq : ∀ x : Fin k → ℝ,
                tail.map (evalPoly x) = idxs_L.map fun j => (G.map (evalPoly x))[j]?.getD 0 := by
              intro x
              apply List.ext_getElem (by simp [idxs_L])
              intro t ht1 ht2
              simp only [List.length_map] at ht1
              have hlt : t + 2 < G.length := by
                simp only [G,List.length_cons,List.length_append]; omega
              have hlt_map : t + 2 < (G.map (evalPoly x)).length := by simp [hlt]
              have hGt : G[t + 2]'hlt = tail[t]'ht1 := by
                change ((0 :: derivative P :: tail) ++ _)[t + 2]'hlt = tail[t]'ht1
                rw [List.getElem_append_left (by simp; omega)]
                rfl
              simp only [idxs_L,List.getElem_map,List.getElem_range]
              rw [List.getElem?_eq_getElem hlt_map,Option.getD_some,List.getElem_map,hGt]
            apply hormander_step_1D (G₁ := G.map (evalPoly x₁)) (G₂ := G.map (evalPoly x₂))
              (by omega) (by omega) (by rw [hp1_lc,hp2_lc]; exact hs _ hP_lc_in)
              hG_len (hCG x₁ x₂ hsG) hG_zero 1 hidx_d
              (by simp [G,evalPoly_derivative]) (by simp [G,evalPoly_derivative])
              idxs_L hidxs_L (hL_eq x₁) (hL_eq x₂)
            -- Verify pseudo-remainder condition for every j ∈ 1 :: idxs_L!
            intro j hj_mem hj_lt hj_nz
            simp only [List.length_map] at hj_lt
            simp only [List.getElem_map] at hj_nz ⊢
            rcases List.mem_cons.mp hj_mem with rfl | hjL
            · -- j = 1: G[1] = derivative P!
              have hG1 : G[1]'hj_lt = derivative P := rfl
              rw [hG1] at hj_nz ⊢
              let r := pseudoRem P (derivative P)
              have hr_mem : r.2.2 ∈ G := by simp [G,r]
              obtain ⟨r_idx,hr_lt,hr_eq⟩ := List.getElem_of_mem hr_mem
              have hd_lc : (derivative P).leadingCoeff = P.leadingCoeff * ((D + 1 : ℕ) : MvR k) := by
                have hdnz : (derivative P).coeff D ≠ 0 := by
                  rw [Polynomial.coeff_derivative]
                  have h1 : P.coeff (D + 1) = P.leadingCoeff := by
                    rw [Polynomial.leadingCoeff,hPdeg]
                  rw [h1]
                  intro h0
                  have he := congrArg (MvPolynomial.eval x₁) h0
                  simp only [map_mul,map_add,map_natCast,map_one,map_zero] at he
                  rcases mul_eq_zero.mp he with h1' | h2'
                  · exact hP_l1 h1'
                  · have hpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
                    linarith
                have hdeg_d : (derivative P).natDegree = D :=
                  le_antisymm hderiv_deg (Polynomial.le_natDegree_of_ne_zero hdnz)
                rw [Polynomial.leadingCoeff,hdeg_d,Polynomial.coeff_derivative,
                  Polynomial.leadingCoeff,hPdeg]
                push_cast; rfl
              have hdl1 : MvPolynomial.eval x₁ (derivative P).leadingCoeff ≠ 0 := by
                rw [hd_lc,map_mul,map_natCast]
                exact mul_ne_zero hP_l1 (Nat.cast_ne_zero.mpr (by omega))
              have hdl2 : MvPolynomial.eval x₂ (derivative P).leadingCoeff ≠ 0 := by
                rw [hd_lc,map_mul,map_natCast]
                exact mul_ne_zero hP_l2 (Nat.cast_ne_zero.mpr (by omega))
              have hdl_in : (derivative P).leadingCoeff ∈ C :=
                hsGc (derivative P) (by simp [G]) _
                  (List.mem_map.mpr ⟨(derivative P).natDegree,List.mem_range.mpr (by omega),rfl⟩)
              refine ⟨(MvPolynomial.eval x₁ (derivative P).leadingCoeff) ^ r.1,
                (MvPolynomial.eval x₂ (derivative P).leadingCoeff) ^ r.1,
                evalPoly x₁ r.2.1,evalPoly x₂ r.2.1,r_idx,by simp [hr_lt],
                pow_ne_zero _ hdl1,pow_ne_zero _ hdl2,rsign_pow_eq (hs _ hdl_in) r.1,?_,?_⟩
              · have hs1 := congrArg (evalPoly x₁) (pseudoRem_spec P (derivative P)).1
                rw [evalPoly_mul,evalPoly_add,evalPoly_mul,evalPoly_C,map_pow] at hs1
                rw [hr_eq]; exact hs1
              · have hs2 := congrArg (evalPoly x₂) (pseudoRem_spec P (derivative P)).1
                rw [evalPoly_mul,evalPoly_add,evalPoly_mul,evalPoly_C,map_pow] at hs2
                have hG1' : G[1]'(by omega) = derivative P := rfl
                rw [hr_eq,hG1']; exact hs2
            · -- j ∈ idxs_L: G[j] = tail[t]!
              obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hjL
              rw [List.mem_range] at ht
              have hGt : G[t + 2]'hj_lt = tail[t]'ht := by
                change ((0 :: derivative P :: tail) ++ _)[t + 2]'hj_lt = tail[t]'ht
                rw [List.getElem_append_left (by simp; omega)]
                rfl
              rw [hGt] at hj_nz ⊢
              let Q := tail[t]'ht
              have hQ_mem_tail : Q ∈ tail := List.getElem_mem ht
              by_cases hQD : Q.natDegree = D + 1
              · -- Q has degree D+1, so Q ∈ L has nonzero leading coeff at x₁ and x₂!
                have hQ_mem_L : Q ∈ L := List.mem_of_mem_eraseIdx hQ_mem_tail
                obtain ⟨q_idx,hq_lt,hq_eq⟩ := List.getElem_of_mem hQ_mem_L
                have hQl1 : MvPolynomial.eval x₁ Q.leadingCoeff ≠ 0 :=
                  hq_eq ▸ hvan ⟨q_idx,hq_lt⟩ (hq_eq.symm ▸ hQD)
                have hQ_lc_in : Q.leadingCoeff ∈ C :=
                  hsL Q hQ_mem_L _ (List.mem_map.mpr ⟨Q.natDegree,List.mem_range.mpr (by omega),rfl⟩)
                have hQl2 : MvPolynomial.eval x₂ Q.leadingCoeff ≠ 0 := fun h0 => by
                  have he := hs _ hQ_lc_in
                  rw [h0,rsign_eq_zero.mpr rfl] at he
                  exact hQl1 (rsign_eq_zero.mp he)
                let r := pseudoRem P Q
                have hr_mem : r.2.2 ∈ G := by
                  simp only [G,List.mem_cons,List.mem_append,List.mem_flatMap]
                  exact Or.inr (Or.inr ⟨Q,hQ_mem_tail,by simp [extraQ,hQD,r]⟩)
                obtain ⟨r_idx,hr_lt,hr_eq⟩ := List.getElem_of_mem hr_mem
                refine ⟨(MvPolynomial.eval x₁ Q.leadingCoeff) ^ r.1,
                  (MvPolynomial.eval x₂ Q.leadingCoeff) ^ r.1,
                  evalPoly x₁ r.2.1,evalPoly x₂ r.2.1,r_idx,by simp [hr_lt],
                  pow_ne_zero _ hQl1,pow_ne_zero _ hQl2,rsign_pow_eq (hs _ hQ_lc_in) r.1,?_,?_⟩
                · have hs1 := congrArg (evalPoly x₁) (pseudoRem_spec P Q).1
                  rw [evalPoly_mul,evalPoly_add,evalPoly_mul,evalPoly_C,map_pow] at hs1
                  rw [hr_eq]; exact hs1
                · have hs2 := congrArg (evalPoly x₂) (pseudoRem_spec P Q).1
                  rw [evalPoly_mul,evalPoly_add,evalPoly_mul,evalPoly_C,map_pow] at hs2
                  rw [hr_eq,hGt]; exact hs2
              · -- Q has degree ≤ D: pick truncation Q' ∈ truncList Q matching evalPoly x₁ Q!
                obtain ⟨Q',hQ'mem,hQ'eq1,hQ'l1⟩ := exists_trunc_eq hj_nz
                have hQ'_ne0 : Q' ≠ 0 := fun hz => by
                  rw [hz,Polynomial.leadingCoeff_zero,map_zero] at hQ'l1; exact hQ'l1 rfl
                have hQ'_in_G : Q' ∈ G := by
                  simp only [G,List.mem_cons,List.mem_append,List.mem_flatMap]
                  exact Or.inr (Or.inr ⟨Q,hQ_mem_tail,by simp [extraQ,hQD]; exact ⟨Q',hQ'mem,Or.inl rfl⟩⟩)
                have hQ'_lc_in : Q'.leadingCoeff ∈ C :=
                  hsGc Q' hQ'_in_G _ (List.mem_map.mpr ⟨Q'.natDegree,List.mem_range.mpr (by omega),rfl⟩)
                have hQ'l2 : MvPolynomial.eval x₂ Q'.leadingCoeff ≠ 0 := fun h0 => by
                  have he := hs _ hQ'_lc_in
                  rw [h0,rsign_eq_zero.mpr rfl] at he
                  exact hQ'l1 (rsign_eq_zero.mp he)
                -- Also show evalPoly x₂ Q' = evalPoly x₂ Q (every coeff > Q'.natDegree of Q vanishes at x₁, hence x₂!)
                have hQ'eq2 : evalPoly x₂ Q' = evalPoly x₂ Q := by
                  have htrunc_coeff : ∀ (m : ℕ) (A B : PolyR k), B ∈ truncAux m A → B ≠ 0 →
                      ∀ d : ℕ, B.coeff d = if d ≤ B.natDegree then A.coeff d else 0 := by
                    intro m
                    induction m with
                    | zero =>
                      intro A B hB _ d
                      simp only [truncAux,List.mem_singleton] at hB
                      subst hB
                      split_ifs with hd
                      · rfl
                      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hd)
                    | succ m ih =>
                      intro A B hB hBnz d
                      simp only [truncAux,List.mem_cons] at hB
                      rcases hB with rfl | hB'
                      · split_ifs with hd
                        · rfl
                        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hd)
                      · rw [ih A.eraseLead B hB' hBnz d]
                        split_ifs with hd
                        · have hle : B.natDegree ≤ A.eraseLead.natDegree := truncAux_deg_le m A.eraseLead B hB'
                          have hlt : A.eraseLead.natDegree < A.natDegree := by
                            rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero A with hlt | hz
                            · exact hlt
                            · rw [hz] at hB'
                              exact (hBnz (truncAux_zero_eq_zero m hB')).elim
                          exact Polynomial.eraseLead_coeff_of_ne d (by omega)
                        · rfl
                  ext d
                  rw [evalPoly_coeff,evalPoly_coeff]
                  have hcB := htrunc_coeff Q.natDegree Q Q' hQ'mem hQ'_ne0 d
                  rw [hcB]
                  split_ifs with hd
                  · rfl
                  · rw [map_zero]
                    have hc1 := congrArg (fun p : Polynomial ℝ => p.coeff d) hQ'eq1
                    rw [evalPoly_coeff,evalPoly_coeff,hcB,ite_eq_right hd,map_zero] at hc1
                    by_cases hdQ : d ≤ Q.natDegree
                    · have hQd_in : Q.coeff d ∈ C := hsL Q (List.mem_of_mem_eraseIdx hQ_mem_tail) _
                        (List.mem_map.mpr ⟨d,List.mem_range.mpr (by omega),rfl⟩)
                      have he := hs _ hQd_in
                      rw [← hc1,rsign_eq_zero.mpr rfl] at he
                      exact (rsign_eq_zero.mp he.symm).symm
                    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hdQ),map_zero]
                let r := pseudoRem P Q'
                have hr_mem : r.2.2 ∈ G := by
                  simp only [G,List.mem_cons,List.mem_append,List.mem_flatMap]
                  exact Or.inr (Or.inr ⟨Q,hQ_mem_tail,by simp [extraQ,hQD]; exact ⟨Q',hQ'mem,Or.inr rfl⟩⟩)
                obtain ⟨r_idx,hr_lt,hr_eq⟩ := List.getElem_of_mem hr_mem
                refine ⟨(MvPolynomial.eval x₁ Q'.leadingCoeff) ^ r.1,
                  (MvPolynomial.eval x₂ Q'.leadingCoeff) ^ r.1,
                  evalPoly x₁ r.2.1,evalPoly x₂ r.2.1,r_idx,by simp [hr_lt],
                  pow_ne_zero _ hQ'l1,pow_ne_zero _ hQ'l2,rsign_pow_eq (hs _ hQ'_lc_in) r.1,?_,?_⟩
                · have hs1 := congrArg (evalPoly x₁) (pseudoRem_spec P Q').1
                  rw [evalPoly_mul,evalPoly_add,evalPoly_mul,evalPoly_C,map_pow] at hs1
                  rw [hr_eq,← hQ'eq1]; exact hs1
                · have hs2 := congrArg (evalPoly x₂) (pseudoRem_spec P Q').1
                  rw [evalPoly_mul,evalPoly_add,evalPoly_mul,evalPoly_C,map_pow] at hs2
                  rw [hr_eq,hGt,← hQ'eq2]; exact hs2
          -- Restore P from front back to index i₀!
          apply signSeq_move_front (i := i₀.val) (by simp) (by simp)
          simpa [P,tail,map_eraseIdx] using hfront
      · -- No element of L has degree D+1
        push Not at hex
        have hleD : ∀ P ∈ L, P.natDegree ≤ D := by
          intro P hP
          obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hP
          have hne : L[i].natDegree ≠ D + 1 := hex ⟨i,hi⟩
          have := hdeg _ hP
          omega
        exact ihD L.length L hleD List.countP_le_length

/-! ## Semialgebraic sets and Tarski–Seidenberg projection -/

def IsSemialg {k : ℕ} (S : Set (Fin k → ℝ)) : Prop :=
  ∃ C : List (MvR k), ∀ x₁ x₂ : Fin k → ℝ, SameSigns C x₁ x₂ → (x₁ ∈ S ↔ x₂ ∈ S)

theorem isSemialg_eq (P : MvR k) : IsSemialg {x : Fin k → ℝ | MvPolynomial.eval x P = 0} := by
  refine ⟨[P],fun x₁ x₂ hs => ?_⟩
  have h := hs P (by simp)
  constructor <;> intro h0
  · rw [h0,rsign_eq_zero.mpr rfl] at h; exact rsign_eq_zero.mp h.symm
  · rw [h0,rsign_eq_zero.mpr rfl] at h; exact rsign_eq_zero.mp h

theorem isSemialg_lt (P : MvR k) : IsSemialg {x : Fin k → ℝ | MvPolynomial.eval x P < 0} := by
  refine ⟨[P],fun x₁ x₂ hs => ?_⟩
  have h := hs P (by simp)
  constructor <;> intro h0
  · rw [rsign_eq_neg.mpr h0] at h; exact rsign_eq_neg.mp h.symm
  · rw [rsign_eq_neg.mpr h0] at h; exact rsign_eq_neg.mp h

theorem isSemialg_le (P : MvR k) : IsSemialg {x : Fin k → ℝ | MvPolynomial.eval x P ≤ 0} := by
  refine ⟨[P],fun x₁ x₂ hs => ?_⟩
  have h := hs P (by simp)
  have hiff : ∀ r : ℝ, r ≤ 0 ↔ rsign r ≠ .pos := fun r => by
    rw [ne_eq,rsign_eq_pos,not_lt]
  change MvPolynomial.eval x₁ P ≤ 0 ↔ MvPolynomial.eval x₂ P ≤ 0
  rw [hiff,hiff,h]

theorem isSemialg_compl {S : Set (Fin k → ℝ)} (hS : IsSemialg S) : IsSemialg Sᶜ := by
  obtain ⟨C,hC⟩ := hS
  exact ⟨C,fun x₁ x₂ hs => not_congr (hC x₁ x₂ hs)⟩

theorem isSemialg_inter {S₁ S₂ : Set (Fin k → ℝ)} (h₁ : IsSemialg S₁) (h₂ : IsSemialg S₂) :
    IsSemialg (S₁ ∩ S₂) := by
  obtain ⟨C₁,hC₁⟩ := h₁
  obtain ⟨C₂,hC₂⟩ := h₂
  refine ⟨C₁ ++ C₂,fun x₁ x₂ hs => ?_⟩
  have s1 := hC₁ x₁ x₂ (hs.mono fun Q hQ => List.mem_append_left _ hQ)
  have s2 := hC₂ x₁ x₂ (hs.mono fun Q hQ => List.mem_append_right _ hQ)
  exact and_congr s1 s2

theorem isSemialg_union {S₁ S₂ : Set (Fin k → ℝ)} (h₁ : IsSemialg S₁) (h₂ : IsSemialg S₂) :
    IsSemialg (S₁ ∪ S₂) := by
  obtain ⟨C₁,hC₁⟩ := h₁
  obtain ⟨C₂,hC₂⟩ := h₂
  refine ⟨C₁ ++ C₂,fun x₁ x₂ hs => ?_⟩
  have s1 := hC₁ x₁ x₂ (hs.mono fun Q hQ => List.mem_append_left _ hQ)
  have s2 := hC₂ x₁ x₂ (hs.mono fun Q hQ => List.mem_append_right _ hQ)
  exact or_congr s1 s2

theorem isSemialg_univ : IsSemialg (univ : Set (Fin k → ℝ)) :=
  ⟨[],fun _ _ _ => Iff.rfl⟩

theorem isSemialg_iInter_fin {ι : Type} [Fintype ι] {S : ι → Set (Fin k → ℝ)}
    (hS : ∀ i, IsSemialg (S i)) : IsSemialg (⋂ i, S i) := by
  classical
  choose C hC using hS
  refine ⟨Finset.univ.toList.flatMap C,fun x₁ x₂ hs => ?_⟩
  simp only [mem_iInter]
  refine forall_congr' fun i => hC i x₁ x₂ (hs.mono fun Q hQ => ?_)
  exact List.mem_flatMap.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ i),hQ⟩

/-- Split an `(k+1)`-variable polynomial into a univariate polynomial in its last
variable over `MvPolynomial (Fin k) ℝ`. -/
def splitLast (P : MvR (k + 1)) : PolyR k :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i : Fin (k + 1) =>
      if h : i.val < k then Polynomial.C (MvPolynomial.X ⟨i.val,h⟩) else Polynomial.X) P

theorem eval_splitLast (P : MvR (k + 1)) (x : Fin k → ℝ) (t : ℝ) :
    (evalPoly x (splitLast P)).eval t = MvPolynomial.eval (Fin.snoc x t) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [splitLast,evalPoly]
  | add p q ihp ihq =>
    have hadd : splitLast (p + q) = splitLast p + splitLast q := map_add _ p q
    rw [hadd,evalPoly_add,Polynomial.eval_add,ihp,ihq,map_add]
  | mul_X p i ihp =>
    have hmul : splitLast (p * MvPolynomial.X i) = splitLast p * splitLast (MvPolynomial.X i) :=
      map_mul _ p _
    rw [hmul,evalPoly_mul,Polynomial.eval_mul,ihp,map_mul]
    congr 1
    simp only [splitLast,MvPolynomial.eval₂Hom_X',MvPolynomial.eval_X]
    by_cases hi : i.val < k
    · simp only [hi,↓reduceDIte,evalPoly_C,Polynomial.eval_C,MvPolynomial.eval_X]
      have he : i = Fin.castSucc ⟨i.val,hi⟩ := rfl
      conv_rhs => rw [he]
      rw [Fin.snoc_castSucc]
    · simp only [hi,↓reduceDIte]
      have he : i = Fin.last k := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      rw [he,Fin.snoc_last]
      simp [evalPoly]

/-- Tarski–Seidenberg 1-variable projection theorem! -/
theorem isSemialg_proj {S : Set (Fin (k + 1) → ℝ)} (hS : IsSemialg S) :
    IsSemialg {x : Fin k → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ S} := by
  obtain ⟨L_mv,hL⟩ := hS
  let L : List (PolyR k) := L_mv.map splitLast
  let D := L.foldr (fun P m => max P.natDegree m) 0
  have hdeg : ∀ P ∈ L, P.natDegree ≤ D := by
    have haux : ∀ l : List (PolyR k), ∀ P ∈ l, P.natDegree ≤ l.foldr (fun P m => max P.natDegree m) 0 := by
      intro l
      induction l with
      | nil => intro P hP; exact (List.not_mem_nil hP).elim
      | cons a rest ih =>
        intro P hP
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hP with rfl | h'
        · exact le_max_left _ _
        · exact (ih P h').trans (le_max_right _ _)
    exact haux L
  obtain ⟨C,hC⟩ := hormander_same_signSeq D L.length L hdeg List.countP_le_length
  refine ⟨C,fun x₁ x₂ hs => ?_⟩
  have hseq := hC x₁ x₂ hs
  have hdir : ∀ y₁ y₂ : Fin k → ℝ,
      signSeq (L.map (evalPoly y₁)) = signSeq (L.map (evalPoly y₂)) →
      (∃ t : ℝ, Fin.snoc y₁ t ∈ S) → ∃ t : ℝ, Fin.snoc y₂ t ∈ S := by
    intro y₁ y₂ hsq ⟨t₁,ht₁⟩
    let v := signVec (L.map (evalPoly y₁)) t₁
    have hv1 : v ∈ signSeq (L.map (evalPoly y₁)) := mem_signSeq_iff.mpr ⟨t₁,rfl⟩
    rw [hsq,mem_signSeq_iff] at hv1
    obtain ⟨t₂,ht₂⟩ := hv1
    refine ⟨t₂,(hL (Fin.snoc y₁ t₁) (Fin.snoc y₂ t₂) ?_).mp ht₁⟩
    intro Q hQ
    obtain ⟨idx,hidx,rfl⟩ := List.getElem_of_mem hQ
    have he := congrArg (fun l : List RSign => l[idx]?) ht₂
    simp only [v,signVec,L,List.map_map,List.getElem?_map,List.getElem?_eq_getElem hidx,
      Option.map_some,Option.some.injEq,Function.comp_apply,eval_splitLast] at he
    exact he.symm
  exact ⟨hdir x₁ x₂ hseq,hdir x₂ x₁ hseq.symm⟩

/-- Multi-variable Tarski–Seidenberg projection! -/
theorem isSemialg_proj_many : ∀ (m : ℕ) {k : ℕ} {S : Set (Fin (k + m) → ℝ)},
    IsSemialg S →
    IsSemialg {x : Fin k → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ S} := by
  intro m
  induction m with
  | zero =>
    intro k S hS
    obtain ⟨C,hC⟩ := hS
    refine ⟨C,fun x₁ x₂ hs => ?_⟩
    have happ : ∀ x : Fin k → ℝ, Fin.append x (Fin.elim0 : Fin 0 → ℝ) = x := fun x => by
      funext i
      exact Fin.append_left x Fin.elim0 i
    constructor
    · rintro ⟨y,hy⟩
      have hy0 : y = Fin.elim0 := funext fun i => i.elim0
      subst hy0
      rw [happ] at hy
      exact ⟨Fin.elim0,by rw [happ]; exact (hC x₁ x₂ hs).mp hy⟩
    · rintro ⟨y,hy⟩
      have hy0 : y = Fin.elim0 := funext fun i => i.elim0
      subst hy0
      rw [happ] at hy
      exact ⟨Fin.elim0,by rw [happ]; exact (hC x₁ x₂ hs).mpr hy⟩
  | succ m ih =>
    intro k S hS
    have h1 : IsSemialg {z : Fin (k + m) → ℝ | ∃ t : ℝ, Fin.snoc z t ∈ S} :=
      isSemialg_proj hS
    have h2 := ih h1
    obtain ⟨C,hC⟩ := h2
    refine ⟨C,fun x₁ x₂ hs => ?_⟩
    have heqv : ∀ x : Fin k → ℝ,
        (∃ y : Fin (m + 1) → ℝ, Fin.append x y ∈ S) ↔
        (∃ y : Fin m → ℝ, ∃ t : ℝ, Fin.snoc (Fin.append x y) t ∈ S) := by
      intro x
      constructor
      · rintro ⟨y,hy⟩
        refine ⟨Fin.init y,y (Fin.last m),?_⟩
        have heq : Fin.snoc (Fin.append x (Fin.init y)) (y (Fin.last m)) = Fin.append x y := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_last]
            change y (Fin.last m) = Fin.append x y (Fin.natAdd k (Fin.last m))
            rw [Fin.append_right]
          · rw [Fin.snoc_castSucc]
            refine Fin.addCases (fun a => ?_) (fun b => ?_) j
            · rw [Fin.append_left]
              change x a = Fin.append x y (Fin.castAdd (m + 1) a)
              rw [Fin.append_left]
            · rw [Fin.append_right]
              change y b.castSucc = Fin.append x y (Fin.natAdd k b.castSucc)
              rw [Fin.append_right]
        rwa [heq]
      · rintro ⟨y,t,hyt⟩
        refine ⟨Fin.snoc y t,?_⟩
        have heq : Fin.append x (Fin.snoc y t) = Fin.snoc (Fin.append x y) t := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_last]
            change Fin.append x (Fin.snoc y t) (Fin.natAdd k (Fin.last m)) = t
            rw [Fin.append_right,Fin.snoc_last]
          · rw [Fin.snoc_castSucc]
            refine Fin.addCases (fun a => ?_) (fun b => ?_) j
            · rw [Fin.append_left]
              change Fin.append x (Fin.snoc y t) (Fin.castAdd (m + 1) a) = x a
              rw [Fin.append_left]
            · rw [Fin.append_right]
              change Fin.append x (Fin.snoc y t) (Fin.natAdd k b.castSucc) = y b
              rw [Fin.append_right,Fin.snoc_castSucc]
        rwa [heq]
    change (∃ y : Fin (m + 1) → ℝ, Fin.append x₁ y ∈ S) ↔
      (∃ y : Fin (m + 1) → ℝ, Fin.append x₂ y ∈ S)
    rw [heqv x₁,heqv x₂]
    exact hC x₁ x₂ hs

end RealQE
end Weyl
