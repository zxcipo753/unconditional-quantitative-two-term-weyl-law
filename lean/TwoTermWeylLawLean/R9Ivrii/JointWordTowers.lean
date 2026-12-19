module
public import TwoTermWeylLawLean.R9Ivrii.JointWordModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! ## Base cases, admissible towers, residual cubic descent, and Assertions 0 & 1

Modular building blocks for `JointWordInduction.lean` (§§12.2–12.4, §13.4, §18.1):
- Algebraic-element helpers (`isAlgebraic_of_symSplit`, `isAlgebraic_sup_of_base`,
  `sup_eq_adjoin_of_eq_adjoin`, `freeOver_self`);
- Cast-free path slicing combinators (`castPath_splitL`, `castPath_splitR`, `takePath`);
- Base cases `indAll_zero` and `indAll_one`;
- Unified tower builder `build_admissible_tower` for both `SymSplit.one_sheet_tower` and
  `SymSplitPair.residual_cubic_unavailable`;
- `residual_cubic_descent`: packages both available and unavailable residual cubic cases (§12.2);
- `step_nonalgFree` (Assertion 0 at `N + 1`) and `step_algSplit` (Assertion 1 at `N + 1`). -/

@[expose] public section
noncomputable section

open Equiv

namespace Ivrii.Formal

section FieldHelpers

variable {M : Type} [Field M] [CharZero M]

omit [CharZero M] in
/-- If `SymSplit E H N m Δ`, every element of `N` is algebraic over `E`. -/
theorem isAlgebraic_of_symSplit {E H N : Subfield M} {m : ℕ} {Δ : M}
    (s : SymSplit E H N m Δ) :
    let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
    ∀ x : M, x ∈ N → IsAlgebraic (↥E) x := by
  intro _
  let NE : IntermediateField (↥E) M := subfieldToIF (s.hEH.trans s.hHN)
  obtain ⟨hfin, _, _, _, _, _, _, _, _, _, _⟩ := s.exists_galois
  have _ : Algebra.IsIntegral (↥E) NE := Algebra.IsIntegral.of_finite (↥E) NE
  intro x hx
  have hint : IsIntegral (↥E) (⟨x, hx⟩ : NE) := Algebra.IsIntegral.isIntegral (R := ↥E) (⟨x, hx⟩ : NE)
  obtain ⟨p, hp_monic, hp_eval⟩ := hint
  refine ⟨p, hp_monic.ne_zero, ?_⟩
  have h1 := congrArg NE.val.toRingHom hp_eval
  rw [Polynomial.hom_eval₂, map_zero] at h1
  exact h1

omit [CharZero M] in
/-- If `K ≤ E` and every element of `H` is algebraic over `K`, then every element of `E ⊔ H`
is algebraic over `E`. -/
theorem isAlgebraic_sup_of_base {K E H : Subfield M} (hKE : K ≤ E)
    (halg : let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
      ∀ x : M, x ∈ H → IsAlgebraic (↥K) x) :
    let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
    ∀ x : M, x ∈ E ⊔ H → IsAlgebraic (↥E) x := by
  intro _
  let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
  have hlift : ∀ x : M, IsAlgebraic (↥K) x → IsAlgebraic (↥E) x := by
    intro x ⟨p, hp0, hpeval⟩
    let emb : ↥K →+* ↥E :=
      { toFun := fun r => ⟨r.1, hKE r.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hemb_inj : Function.Injective emb := fun a b h =>
      Subtype.ext (congrArg (Subtype.val : ↥E → M) h)
    refine ⟨p.map emb, (Polynomial.map_ne_zero_iff hemb_inj).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hpeval
  let algSub : Subfield M :=
    { carrier := {x : M | IsAlgebraic (↥E) x}
      mul_mem' := fun ha hb => isAlgebraic_iff_isIntegral.mpr
        ((isAlgebraic_iff_isIntegral.mp ha).mul (isAlgebraic_iff_isIntegral.mp hb))
      one_mem' := isAlgebraic_iff_isIntegral.mpr isIntegral_one
      add_mem' := fun ha hb => isAlgebraic_iff_isIntegral.mpr
        ((isAlgebraic_iff_isIntegral.mp ha).add (isAlgebraic_iff_isIntegral.mp hb))
      zero_mem' := isAlgebraic_iff_isIntegral.mpr isIntegral_zero
      neg_mem' := fun ha => isAlgebraic_iff_isIntegral.mpr (isAlgebraic_iff_isIntegral.mp ha).neg
      inv_mem' := fun {x} hx => hx.inv }
  have hE_le : E ≤ algSub := fun x hx =>
    isAlgebraic_iff_isIntegral.mpr (isIntegral_algebraMap (x := (⟨x, hx⟩ : ↥E)))
  have hH_le : H ≤ algSub := fun x hx => hlift x (halg x hx)
  exact fun x hx => (sup_le hE_le hH_le : E ⊔ H ≤ algSub) hx

omit [CharZero M] in
/-- If `E' = E(d)` (for `E ≤ E'`), then for any subfield `N`, `N ⊔ E' = (N ⊔ E)(d)`. -/
theorem sup_eq_adjoin_of_eq_adjoin {N E E' : Subfield M} {d : M}
    (hEE' : E ≤ E')
    (hE' : let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
      E' = (IntermediateField.adjoin (↥E) ({d} : Set M)).toSubfield) :
    let _ : Algebra (↥(N ⊔ E)) M := RingHom.toAlgebra (N ⊔ E).subtype
    N ⊔ E' = (IntermediateField.adjoin (↥(N ⊔ E)) ({d} : Set M)).toSubfield := by
  intro _
  let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
  have hdE' : d ∈ E' := by
    rw [hE']
    exact IntermediateField.subset_adjoin (↥E) ({d} : Set M) (Set.mem_singleton d)
  apply le_antisymm
  · refine sup_le (fun x hx => IntermediateField.algebraMap_mem _ (⟨x, le_sup_left (a := N) (b := E) hx⟩ : ↥(N ⊔ E))) ?_
    rw [hE']
    rw [IntermediateField.adjoin_toSubfield]
    rw [Subfield.closure_le]
    rintro x (⟨r, rfl⟩ | hx)
    · exact IntermediateField.algebraMap_mem _ (⟨r.1, le_sup_right (a := N) (b := E) r.2⟩ : ↥(N ⊔ E))
    · rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.subset_adjoin (↥(N ⊔ E)) ({d} : Set M) (Set.mem_singleton d)
  · rw [IntermediateField.adjoin_toSubfield]
    rw [Subfield.closure_le]
    rintro x (⟨r, rfl⟩ | hx)
    · exact (sup_le_sup_left hEE' N) r.2
    · rw [Set.mem_singleton_iff.mp hx]
      exact le_sup_right (a := N) (b := E') hdE'

/-- Base case of `FreeOver`: any regular extension `H / K` is `FreeOver K H K`. -/
theorem freeOver_self {K H : Subfield M} (hKH : K ≤ H)
    (hreg : let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
      ∀ x : M, x ∈ H → IsAlgebraic (↥K) x → x ∈ K) :
    FreeOver K H K := by
  classical
  refine ⟨hKH, le_rfl, hreg, ?_⟩
  let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
  let KK : IntermediateField (↥K) M := subfieldToIF (le_rfl : K ≤ K)
  let bK : Module.Basis (Fin 1) (↥K) KK :=
    Module.Basis.mk
      (v := fun _ => (1 : KK))
      (Fintype.linearIndependent_iff.mpr fun g hg i => by
        have h1 : g 0 • (1 : KK) = 0 := by simpa using hg
        have h2 : g 0 = 0 := by
          have := congrArg (Subtype.val : KK → M) h1
          change (g 0 : M) * 1 = 0 at this
          rw [mul_one] at this
          exact Subtype.ext this
        fin_cases i; exact h2)
      (by
        rw [top_le_iff, eq_top_iff]
        intro x _
        have hx : x = (⟨x.1, x.2⟩ : ↥K) • (1 : KK) := Subtype.ext (by change x.1 = x.1 * 1; ring)
        rw [hx]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
  apply IntermediateField.LinearDisjoint.of_basis_right bK
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 : (g 0 : M) * 1 = 0 := by simpa [bK] using hg
  rw [mul_one] at h1
  fin_cases i
  exact Subtype.ext h1

omit [CharZero M] in
/-- If `SymSplit E H N m Δ` and `E' / E` is regular, then `N` is disjoint from `E'` over `E`. -/
theorem SymSplit.disj_of_regular {E H N E' : Subfield M} {m : ℕ} {Δ : M}
    (s : SymSplit E H N m Δ)
    (hreg : let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
      ∀ z : M, z ∈ E' → IsAlgebraic (↥E) z → z ∈ E) :
    ∀ z : M, z ∈ N → z ∈ E' → z ∈ E := fun z hzN hzE' =>
  hreg z hzE' (isAlgebraic_of_symSplit s z hzN)

end FieldHelpers

section TowersAndBaseCases

variable {Label : Type} {S : WordSystem Label} {M : Type} [Field M] [CharZero M]
  (rm : ReducedWordModel S M)

/-- Clean alternative to `List.eq_nil_or_concat` directly producing `I ++ [c]`. -/
theorem list_eq_nil_or_append_singleton {α : Type*} (L : List α) :
    L = [] ∨ ∃ I c, L = I ++ [c] := by
  rcases List.eq_nil_or_concat L with rfl | ⟨I, c, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨I, c, List.concat_eq_append⟩

theorem castPath_splitL {W₁ W₁' W₂ W₂' : List (Letter Label)}
    (h₁ : W₁ = W₁') (h₂ : W₂ = W₂') (p : rm.Path (W₁ ++ W₂)) :
    rm.splitL (rm.castPath (congrArg₂ (· ++ ·) h₁ h₂) p) = rm.castPath h₁ (rm.splitL p) := by
  cases h₁; cases h₂; rfl

theorem castPath_splitR {W₁ W₁' W₂ W₂' : List (Letter Label)}
    (h₁ : W₁ = W₁') (h₂ : W₂ = W₂') (p : rm.Path (W₁ ++ W₂)) :
    rm.splitR (rm.castPath (congrArg₂ (· ++ ·) h₁ h₂) p) = rm.castPath h₂ (rm.splitR p) := by
  cases h₁; cases h₂; rfl

theorem rev_singleton_field {c : Letter Label} (p : rm.Path [c]) :
    rm.field (W := [Letter.rev S c]) (rm.rev p) = rm.field p := rm.rev_field p

theorem rev_singleton_end {c : Letter Label} (p : rm.Path [c]) :
    rm.endCut (W := [Letter.rev S c]) (rm.rev p) = rm.startCut p := rm.rev_end p

/-- Helper: `SwapEquiv S [] W'` forces `W' = []`, so nothing is available at front of `[]`. -/
theorem swapEquiv_nil_left {W' : List (Letter Label)} (h : SwapEquiv S [] W') : W' = [] := by
  have hlen := swapEquiv_length S h
  cases W' with
  | nil => rfl
  | cons _ _ => simp at hlen

theorem not_availableAtFront_nil (A : Label) : ¬ AvailableAtFront S A [] := by
  rintro ⟨W', hsw, x, rest, hW', _⟩
  rw [swapEquiv_nil_left hsw] at hW'
  cases hW'

/-- Helper: `AvailableAtFront S A [a]` iff `A = a.label`. -/
theorem availableAtFront_singleton_iff (A : Label) (a : Letter Label) :
    AvailableAtFront S A [a] ↔ A = a.label := by
  rw [availableAtFront_iff_canMoveFront]
  constructor
  · rintro ⟨pre, x, post, heq, hxa, _⟩
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact hxa.symm.trans (congrArg Letter.label heq.1.symm)
    | cons u pre' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      cases pre' <;> simp at heq
  · rintro rfl
    exact ⟨[], a, [], rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩

/-- Reversing `U ++ [c]` splits cleanly into `rev (lastPath p)` and `rev (initPath p)`. -/
theorem rev_init_last {U : List (Letter Label)} {c : Letter Label} (p : rm.Path (U ++ [c])) :
    let q : rm.Path (Letter.rev S c :: wordRev S U) := rm.castPath (wordRev_append S U [c]) (rm.rev p)
    rm.headPath q = rm.rev (rm.lastPath p) ∧
    rm.tailPath q = rm.rev (rm.initPath p) :=
  rm.rev_split p

/-- Base case `N = 0`: all five assertions hold trivially for length `≤ 0`. -/
theorem indAll_zero : IndAll rm 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a U _ hlen; simp at hlen
  · intro a U _ hlen; simp at hlen
  · intro a c I _ hlen; simp at hlen
  · intro m U _ e he hlen; simp at hlen
  · intro W p hlen y hy hy0
    cases W with
    | nil =>
      have hfd := (rm.nil_spec p).2
      constructor
      · intro hw
        rw [hfd] at hw
        exact ⟨[], List.nodup_nil, by simp, (sqEq_one_iff hy0).mpr hw⟩
      · exact rm.inQuadSpan_to_square p
    | cons _ _ => simp at hlen

/-- Base case `N = 1`: all five assertions hold for lengths `≤ 1`. -/
theorem indAll_one : IndAll rm 1 := by
  have h0 := indAll_zero rm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Assertion 0 (`NonalgFreeAt 1`)
    intro a U p hlen hna
    cases U with
    | nil =>
      have hnil := rm.nil_spec (rm.tailPath p)
      have hmid := rm.head_tail_mid p
      rw [hnil.2, ← hmid]
      exact freeOver_self (rm.end_le (rm.headPath p)) (rm.single_nonalg_reg_right (rm.headPath p) hna)
    | cons _ _ => simp at hlen
  · -- Assertion 1 (`AlgSplitAt 1`)
    intro a U p hlen halg
    cases U with
    | nil =>
      have hnil := rm.nil_spec (rm.tailPath p)
      have hmid := rm.head_tail_mid p
      have hEU : rm.field (rm.tailPath p) = rm.lineF (rm.endCut (rm.headPath p)) := by
        rw [hnil.2, ← hmid]
      have hfp : rm.field p = rm.field (rm.headPath p) := by
        rw [rm.head_tail_field p, hEU]
        exact sup_eq_left.mpr (rm.end_le (rm.headPath p))
      have hs := rm.single_alg_split_right (rm.headPath p) halg
      have hsp_eq : rm.splitF a (rm.endCut (rm.headPath p)) ⊔ rm.field (rm.tailPath p) =
          rm.splitF a (rm.endCut (rm.headPath p)) := by
        rw [hEU]
        exact sup_eq_left.mpr (hs.hEH.trans hs.hHN)
      refine ⟨fun _ => ⟨?_, fun z _ hz => hEU ▸ hz⟩, fun hav => absurd hav (not_availableAtFront_nil a.label)⟩
      rw [hsp_eq, hEU, hfp]
      exact hs
    | cons _ _ => simp at hlen
  · -- Assertion 2 (`OppEndsAt 1`)
    intro a c I _ hlen; simp at hlen
  · -- Assertion 3 (`MarkedKernelAt 1`)
    intro m U p e he hlen hm
    cases U with
    | nil =>
      intro p₀ L₀ L₁ H y hy hy0 hw
      have hnil := rm.nil_spec (rm.tailPath p)
      have hmid := rm.head_tail_mid p
      have hfp : rm.field p = H := by
        dsimp only [H, p₀]
        rw [rm.head_tail_field p, hnil.2, ← hmid]
        exact sup_eq_left.mpr (rm.end_le (rm.headPath p))
      rw [hfp] at hw
      refine ⟨fun _ => ⟨[], List.nodup_nil, by simp, (sqEq_one_iff hy0).mpr hw⟩,
        fun hav _ => absurd hav (not_availableAtFront_nil m.label),
        fun hav _ => absurd hav (not_availableAtFront_nil m.label)⟩
    | cons _ _ => simp at hlen
  · -- Assertion 4 (`LineKernelAt 1`)
    intro W p hlen y hy hy0
    cases W with
    | nil => exact h0.2.2.2.2 p (by simp) y hy hy0
    | cons a U =>
      cases U with
      | nil =>
        constructor
        · intro ⟨w, hw, hw2⟩
          cases hk : S.kind a.label with
          | nonalgebraic =>
            let _ : Algebra (↥(rm.lineF (rm.startCut p))) M := RingHom.toAlgebra (rm.lineF (rm.startCut p)).subtype
            have halg_w : IsAlgebraic (↥(rm.lineF (rm.startCut p))) w := by
              refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨y, hy⟩, ?_, ?_⟩
              · intro h0
                have h2 := congrArg (fun q : Polynomial _ => q.coeff 2) h0
                simp at h2
              · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hw2]
                exact sub_self y
            have hwL : w ∈ rm.lineF (rm.startCut p) := rm.single_nonalg_reg p hk w hw halg_w
            exact ⟨[], List.nodup_nil, by simp, (sqEq_one_iff hy0).mpr ⟨w, hwL, hw2⟩⟩
          | quadric =>
            have hs := rm.single_alg_split p (by rw [hk]; intro hc; cases hc)
            rw [hk] at hs
            rcases hs.quadratic_eq_and_sq_cases.2.2 y hy hy0 ⟨w, hw, hw2⟩ with h1 | hΔ
            · exact ⟨[], List.nodup_nil, by simp, h1⟩
            · refine ⟨[a.label], List.nodup_singleton _, fun q hq => ?_, by simpa [signProd] using hΔ⟩
              rw [List.mem_singleton.mp hq]
              exact ⟨hk, (availableAtFront_singleton_iff a.label a).mpr rfl⟩
          | nonquadric e he =>
            have hs := rm.single_alg_split p (by rw [hk]; intro hc; cases hc)
            rw [hk] at hs
            have hpres := hs.preservesSquares he
            have hwL : w ∈ rm.lineF (rm.startCut p) := hpres.2 w hw (hw2 ▸ hy)
            exact ⟨[], List.nodup_nil, by simp, (sqEq_one_iff hy0).mpr ⟨w, hwL, hw2⟩⟩
        · exact rm.inQuadSpan_to_square p
      | cons _ _ => simp at hlen

/-- Prefix slicing of a path `p : Path W` to `Path (W.take k)`. -/
def takePath {W : List (Letter Label)} (p : rm.Path W) (k : ℕ) : rm.Path (W.take k) :=
  rm.splitL (rm.castPath (List.take_append_drop k W).symm p)

theorem takePath_start {W : List (Letter Label)} (p : rm.Path W) (k : ℕ) :
    rm.startCut (takePath rm p k) = rm.startCut p := by
  simp [takePath, rm.splitL_start]

theorem takePath_zero_field {W : List (Letter Label)} (p : rm.Path W) :
    rm.field (takePath rm p 0) = rm.lineF (rm.startCut p) := by
  let t0 : rm.Path [] := takePath rm p 0
  have hnil : rm.field t0 = rm.lineF (rm.startCut t0) := (rm.nil_spec t0).2
  exact hnil.trans (congrArg rm.lineF (takePath_start rm p 0))

theorem takePath_full_field {W : List (Letter Label)} (p : rm.Path W) :
    rm.field (takePath rm p W.length) = rm.field p := by
  have hsf := rm.split_field (rm.castPath (List.take_append_drop W.length W).symm p)
  have hdrop : W.drop W.length = [] := List.drop_length
  have hR_nil : rm.field (rm.splitR (rm.castPath (List.take_append_drop W.length W).symm p)) =
      rm.lineF (rm.startCut (rm.splitR (rm.castPath (List.take_append_drop W.length W).symm p))) := by
    have hcast : rm.field (rm.castPath hdrop (rm.splitR (rm.castPath (List.take_append_drop W.length W).symm p))) =
        rm.lineF (rm.startCut (rm.castPath hdrop (rm.splitR (rm.castPath (List.take_append_drop W.length W).symm p)))) :=
      (rm.nil_spec _).2
    simpa using hcast
  rw [rm.field_castPath, hR_nil, ← rm.split_mid] at hsf
  exact (sup_eq_left.mpr (rm.end_le (takePath rm p W.length))).symm.trans hsf.symm

/-- Splitting `takePath rm p (k + 1)` into `takePath rm p k` followed by `[W[k]]`. -/
theorem takePath_succ_split {W : List (Letter Label)} (p : rm.Path W) {k : ℕ} (hk : k < W.length) :
    let q : rm.Path (W.take k ++ [W[k]]) := rm.castPath (List.take_succ_eq_append_getElem hk) (takePath rm p (k + 1))
    rm.initPath q = takePath rm p k := by
  have hW : (W.take k ++ [W[k]]) ++ W.drop (k + 1) = W := by
    rw [← List.take_succ_eq_append_getElem hk, List.take_append_drop]
  let p3 : rm.Path ((W.take k ++ [W[k]]) ++ W.drop (k + 1)) := rm.castPath hW.symm p
  have hL : rm.splitL p3 =
      rm.castPath (List.take_succ_eq_append_getElem hk) (takePath rm p (k + 1)) := by
    have h1 := castPath_splitL rm (List.take_succ_eq_append_getElem hk) rfl
      (rm.castPath (List.take_append_drop (k + 1) W).symm p)
    rw [rm.castPath_castPath] at h1
    exact h1
  have hR_take : rm.splitL (rm.castPath (List.append_assoc (W.take k) [W[k]] (W.drop (k + 1))) p3) =
      takePath rm p k := by
    have hdrop : [W[k]] ++ W.drop (k + 1) = W.drop k := by
      simp [List.cons_getElem_drop_succ (h := hk)]
    have h1 := castPath_splitL rm (W₁ := W.take k) (W₁' := W.take k) rfl hdrop
      (rm.castPath (List.append_assoc (W.take k) [W[k]] (W.drop (k + 1))) p3)
    rw [rm.castPath_castPath, rm.castPath_castPath, rm.castPath_rfl] at h1
    exact h1.symm
  change rm.splitL (rm.castPath (List.take_succ_eq_append_getElem hk) (takePath rm p (k + 1))) = _
  rw [← hL, ← rm.split_assocL p3]
  exact hR_take

/-- Taking `(k + 1)` letters of `a :: U` preserves `headPath` and gives `takePath (tailPath p) k`. -/
theorem takePath_cons_head_tail {a : Letter Label} {U : List (Letter Label)}
    (p : rm.Path (a :: U)) (k : ℕ) :
    let q : rm.Path (a :: U.take k) := rm.castPath rfl (takePath rm p (k + 1))
    rm.headPath q = rm.headPath p ∧ rm.tailPath q = takePath rm (rm.tailPath p) k := by
  have hW : ([a] ++ U.take k) ++ U.drop k = a :: U := by
    change a :: (U.take k ++ U.drop k) = a :: U; rw [List.take_append_drop]
  let p3 : rm.Path (([a] ++ U.take k) ++ U.drop k) := rm.castPath hW.symm p
  have hL : rm.splitL p3 = takePath rm p (k + 1) := rfl
  have hU : U.take k ++ U.drop k = U := List.take_append_drop k U
  have hsplitL : rm.splitL (rm.castPath (List.append_assoc [a] (U.take k) (U.drop k)) p3) = rm.headPath p := by
    have h1 := castPath_splitL rm (W₁ := [a]) (W₁' := [a]) rfl hU
      (rm.castPath (List.append_assoc [a] (U.take k) (U.drop k)) p3)
    rw [rm.castPath_castPath, rm.castPath_castPath, rm.castPath_rfl] at h1
    exact h1.symm
  have hsplitR : rm.splitR (rm.castPath (List.append_assoc [a] (U.take k) (U.drop k)) p3) =
      rm.castPath hU.symm (rm.tailPath p) := by
    have h1 := castPath_splitR rm (W₁ := [a]) (W₁' := [a]) rfl hU
      (rm.castPath (List.append_assoc [a] (U.take k) (U.drop k)) p3)
    rw [rm.castPath_castPath, rm.castPath_castPath] at h1
    have h2 := congrArg (rm.castPath hU.symm) h1.symm
    simpa [ReducedWordModel.tailPath] using h2
  constructor
  · change rm.splitL (W₁ := [a]) (W₂ := U.take k) (takePath rm p (k + 1)) = rm.headPath p
    rw [← hL, ← rm.split_assocL p3]
    exact hsplitL
  · change rm.splitR (W₁ := [a]) (W₂ := U.take k) (takePath rm p (k + 1)) = takePath rm (rm.tailPath p) k
    rw [← hL, ← rm.split_assocM p3]
    exact congrArg rm.splitL hsplitR

/-- Taking `k ≤ P.length` letters of `P ++ R` matches taking `k` letters of `P`. -/
theorem takePath_append_of_le {P R : List (Letter Label)} (p : rm.Path (P ++ R))
    {k : ℕ} (hk : k ≤ P.length) :
    rm.castPath (List.take_append_of_le_length hk) (takePath rm p k) =
      takePath rm (rm.splitL p) k := by
  have hW : (P.take k ++ P.drop k) ++ R = P ++ R := by rw [List.take_append_drop]
  let p3 : rm.Path ((P.take k ++ P.drop k) ++ R) := rm.castPath hW.symm p
  have hL : rm.splitL p3 = rm.castPath (List.take_append_drop k P).symm (rm.splitL p) := by
    have h1 := castPath_splitL rm (List.take_append_drop k P) rfl p3
    rw [rm.castPath_castPath] at h1
    have h2 := congrArg (rm.castPath (List.take_append_drop k P).symm) h1.symm
    simpa using h2
  have hR_take : rm.splitL (rm.castPath (List.append_assoc (P.take k) (P.drop k) R) p3) =
      rm.castPath (List.take_append_of_le_length hk) (takePath rm p k) := by
    have ht : (P ++ R).take k = P.take k := List.take_append_of_le_length hk
    have hd : (P ++ R).drop k = P.drop k ++ R := List.drop_append_of_le_length hk
    have h1 := castPath_splitL rm ht hd (rm.castPath (List.take_append_drop k (P ++ R)).symm p)
    rw [rm.castPath_castPath] at h1
    dsimp only [p3]
    rw [rm.castPath_castPath]
    exact h1
  rw [← hR_take]
  exact (rm.split_assocL p3).trans (congrArg rm.splitL hL)

/-- Associative 3-way split of `a :: (I ++ [c])`. -/
theorem cons_append_split {a c : Letter Label} {I : List (Letter Label)}
    (p : rm.Path (a :: (I ++ [c]))) :
    let p_ic : rm.Path (([a] ++ I) ++ [c]) := rm.castPath (List.append_assoc [a] I [c]).symm p
    rm.headPath (rm.splitL p_ic) = rm.headPath p ∧
    rm.tailPath (rm.splitL p_ic) = rm.initPath (rm.tailPath p) ∧
    rm.splitR p_ic = rm.lastPath (rm.tailPath p) := by
  let p_ic : rm.Path (([a] ++ I) ++ [c]) := rm.castPath (List.append_assoc [a] I [c]).symm p
  have hback : rm.castPath (List.append_assoc [a] I [c]) p_ic = p := by
    dsimp only [p_ic]; rw [rm.castPath_castPath]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have h1 := rm.split_assocL p_ic
    exact h1.symm.trans (congrArg (rm.splitL (W₁ := [a]) (W₂ := I ++ [c])) hback)
  · have h1 := rm.split_assocM p_ic
    exact h1.symm.trans (congrArg (fun q => rm.splitL (rm.splitR (W₁ := [a]) (W₂ := I ++ [c]) q)) hback)
  · have h1 := rm.split_assocR p_ic
    exact h1.symm.trans (congrArg (fun q => rm.splitR (rm.splitR (W₁ := [a]) (W₂ := I ++ [c]) q)) hback)

/-- Unified admissible tower builder (§5.3, §12.2–12.4, §13.4). -/
theorem build_admissible_tower {a : Letter Label} {P R : List (Letter Label)}
    (p : rm.Path (a :: (P ++ R)))
    (halg_a : S.kind a.label ≠ .nonalgebraic)
    (hFree : NonalgFreeAt rm (P.length + R.length))
    (hAlg : AlgSplitAt rm (P.length + R.length))
    (hOpp : OppEndsAt rm (1 + P.length + R.length))
    (hno_exc : ∀ k (hk : k < R.length),
      ¬ (a.label = R[k].label ∧ ∀ x ∈ P ++ R.take k, S.Interch a.label x.label)) :
    let L₁ := rm.endCut (rm.headPath p)
    let pPR := rm.tailPath p
    let pP := rm.splitL pPR
    let pR := rm.splitR pPR
    let N := rm.splitF a L₁ ⊔ rm.field pP
    ∃ E : ℕ → Subfield M,
      E 0 = rm.field pP ∧
      E R.length = rm.field pP ⊔ rm.field pR ∧
      (∀ k < R.length, E k ≤ E (k + 1)) ∧
      (∀ k < R.length,
        PreservesSquares (N ⊔ E k) (N ⊔ E (k + 1)) ∨
        ∃ sq ∈ E (k + 1), sq ^ 2 ∈ E k ∧
          let _ : Algebra (↥(N ⊔ E k)) M := RingHom.toAlgebra (N ⊔ E k).subtype
          N ⊔ E (k + 1) = (IntermediateField.adjoin (↥(N ⊔ E k)) ({sq} : Set M)).toSubfield) := by
  intro L₁ pPR pP pR N
  let E : ℕ → Subfield M := fun k => rm.field (takePath rm pPR (P.length + k))
  have hE0 : E 0 = rm.field pP := by
    have h1 := takePath_append_of_le rm pPR (k := P.length) le_rfl
    have h2 : rm.field (takePath rm pPR (P.length + 0)) = rm.field (takePath rm pP P.length) := by
      simpa using congrArg rm.field h1
    exact h2.trans (takePath_full_field rm pP)
  have hEfull : E R.length = rm.field pP ⊔ rm.field pR := by
    have hlen : P.length + R.length = (P ++ R).length := (List.length_append ..).symm
    change rm.field (takePath rm pPR (P.length + R.length)) = _
    rw [hlen, takePath_full_field rm pPR, rm.split_field pPR]
  have hstep_split : ∀ k (hk : k < R.length),
      let hk' : P.length + k < (P ++ R).length := by simp; omega
      let q : rm.Path ((P ++ R).take (P.length + k) ++ [(P ++ R)[P.length + k]]) :=
        rm.castPath (List.take_succ_eq_append_getElem hk') (takePath rm pPR (P.length + k + 1))
      rm.initPath q = takePath rm pPR (P.length + k) ∧
      E (k + 1) = E k ⊔ rm.field (rm.lastPath q) := by
    intro k hk hk' q
    have hinit : rm.initPath q = takePath rm pPR (P.length + k) :=
      takePath_succ_split rm pPR hk'
    have hfd : E (k + 1) = E k ⊔ rm.field (rm.lastPath q) := by
      have h1 : E (k + 1) = rm.field q := by
        dsimp only [E, q]
        rw [rm.field_castPath, show P.length + (k + 1) = P.length + k + 1 by omega]
      rw [h1, rm.init_last_field q, hinit]
    exact ⟨hinit, hfd⟩
  have hEmono : ∀ k < R.length, E k ≤ E (k + 1) := fun k hk => by
    rw [(hstep_split k hk).2]
    exact le_sup_left
  refine ⟨E, hE0, hEfull, hEmono, ?_⟩
  intro k hk
  have hk' : P.length + k < (P ++ R).length := by simp; omega
  let d : Letter Label := (P ++ R)[P.length + k]
  have hd_eq : d = R[k] := by simp [d, List.getElem_append_right]
  have htake_eq : (P ++ R).take (P.length + k) = P ++ R.take k := by
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  let q : rm.Path ((P ++ R).take (P.length + k) ++ [d]) :=
    rm.castPath (List.take_succ_eq_append_getElem hk') (takePath rm pPR (P.length + k + 1))
  have hq_init : rm.initPath q = takePath rm pPR (P.length + k) := (hstep_split k hk).1
  have hE_succ : E (k + 1) = E k ⊔ rm.field (rm.lastPath q) := (hstep_split k hk).2
  have hEP_le_Ek : rm.field pP ≤ E k := by
    have hsub : ∀ j ≤ k, E 0 ≤ E j := by
      intro j
      induction j with
      | zero => intro _; exact le_rfl
      | succ j ih => intro hj; exact (ih (by omega)).trans (hEmono j (by omega))
    rw [← hE0]; exact hsub k le_rfl
  have hN_sup_Ek : N ⊔ E k = rm.splitF a L₁ ⊔ E k := by
    dsimp only [N]
    rw [sup_assoc, sup_eq_right.mpr hEP_le_Ek]
  -- Consider `qrev : Path (rev d :: wordRev ((P ++ R).take (P.length + k)))`!
  let qrev : rm.Path (Letter.rev S d :: wordRev S ((P ++ R).take (P.length + k))) :=
    rm.castPath (wordRev_append S ((P ++ R).take (P.length + k)) [d]) (rm.rev q)
  have hqrev_split := rev_init_last rm q
  have hqrev_head_fd : rm.field (rm.headPath qrev) = rm.field (rm.lastPath q) := by
    rw [hqrev_split.1]
    exact rev_singleton_field rm (rm.lastPath q)
  have hqrev_tail_fd : rm.field (rm.tailPath qrev) = E k := by
    rw [hqrev_split.2, rm.rev_field, hq_init]
  have hqrev_mid : rm.endCut (rm.headPath qrev) = rm.endCut (rm.initPath q) := by
    rw [hqrev_split.1]
    exact (rev_singleton_end rm (rm.lastPath q)).trans (rm.init_last_mid q).symm
  have hqrev_len : (Letter.rev S d :: wordRev S ((P ++ R).take (P.length + k))).length ≤ P.length + R.length := by
    simp; omega
  by_cases hna_d : S.kind d.label = .nonalgebraic
  · left
    have hfree_Ek : FreeOver (rm.lineF (rm.endCut (rm.headPath qrev)))
        (rm.field (rm.headPath qrev)) (rm.field (rm.tailPath qrev)) :=
      hFree qrev hqrev_len (by simpa using hna_d)
    rw [hqrev_head_fd, hqrev_tail_fd] at hfree_Ek
    have hL₁_le_Ek : rm.lineF L₁ ≤ E k := by
      have h1 : rm.lineF L₁ ≤ rm.field pP := by
        have hm : rm.startCut pP = L₁ := by
          rw [rm.splitL_start, ← rm.head_tail_mid p]
        rw [← hm]; exact rm.start_le pP
      exact h1.trans hEP_le_Ek
    have hs_a := rm.single_alg_split_right (rm.headPath p) halg_a
    have halg_NEk : let _ : Algebra (↥(E k)) M := RingHom.toAlgebra (E k).subtype
        ∀ x : M, x ∈ N ⊔ E k → IsAlgebraic (↥(E k)) x := by
      rw [hN_sup_Ek, sup_comm]
      exact isAlgebraic_sup_of_base hL₁_le_Ek (isAlgebraic_of_symSplit hs_a)
    have hfree_NEk := hfree_Ek.algebraic_ext (le_sup_right : E k ≤ N ⊔ E k) halg_NEk
    have hpres := hfree_NEk.preservesSquares
    have hsup_eq : rm.field (rm.lastPath q) ⊔ (N ⊔ E k) = N ⊔ E (k + 1) := by
      rw [hE_succ]; ac_rfl
    rwa [hsup_eq] at hpres
  · have halg_qrev := hAlg qrev hqrev_len (by simpa using hna_d)
    have hqrev_fd : rm.field qrev = E (k + 1) := by
      rw [rm.head_tail_field qrev, hqrev_head_fd, hqrev_tail_fd, hE_succ, sup_comm]
    have hsym_d : ∃ m_d : ℕ, 2 ≤ m_d ∧
        SymSplit (E k) (E (k + 1)) (rm.splitF d (rm.endCut (rm.initPath q)) ⊔ E k) m_d
          (rm.signClass d.label (rm.endCut (rm.initPath q))) := by
      by_cases hav : AvailableAtFront S (Letter.rev S d).label (wordRev S ((P ++ R).take (P.length + k)))
      · obtain ⟨e, he, _, hs, _⟩ := halg_qrev.2 hav
        rw [hqrev_tail_fd, hqrev_fd, hqrev_mid, rm.splitF_label_eq (Letter.rev S d) d _ rfl] at hs
        exact ⟨e - 1, by omega, hs⟩
      · obtain ⟨hs, _⟩ := halg_qrev.1 hav
        rw [hqrev_tail_fd, hqrev_fd, hqrev_mid, rm.splitF_label_eq (Letter.rev S d) d _ rfl] at hs
        exact ⟨(S.kind d.label).algDeg, MirrorKind.two_le_algDeg hna_d, hs⟩
    obtain ⟨m_d, hm_d2, hs_d⟩ := hsym_d
    by_cases hm_d3 : 3 ≤ m_d
    · left
      have hfull_eq : a :: (P ++ R).take (P.length + k + 1) =
          a :: ((P ++ R).take (P.length + k) ++ [d]) :=
        congrArg (a :: ·) (List.take_succ_eq_append_getElem hk')
      let p_pref : rm.Path (a :: ((P ++ R).take (P.length + k) ++ [d])) :=
        rm.castPath hfull_eq (takePath rm p ((P.length + k + 1) + 1))
      have hct := takePath_cons_head_tail rm p (P.length + k + 1)
      have hp_pref_head : rm.headPath p_pref = rm.headPath p := by
        have h1 := castPath_splitL rm (W₁ := [a]) (W₁' := [a]) rfl
          (List.take_succ_eq_append_getElem hk') (takePath rm p ((P.length + k + 1) + 1))
        exact h1.trans hct.1
      have hp_pref_tail : rm.tailPath p_pref = q := by
        have h1 := castPath_splitR rm (W₁ := [a]) (W₁' := [a]) rfl
          (List.take_succ_eq_append_getElem hk') (takePath rm p ((P.length + k + 1) + 1))
        exact h1.trans (congrArg (rm.castPath (List.take_succ_eq_append_getElem hk')) hct.2)
      have hpref_len : (a :: ((P ++ R).take (P.length + k) ++ [d])).length ≤ 1 + P.length + R.length := by
        simp; omega
      have hpref_no_exc : ¬ (a.label = d.label ∧ ∀ x ∈ (P ++ R).take (P.length + k), S.Interch a.label x.label) := by
        rw [hd_eq, htake_eq]
        exact hno_exc k hk
      have hdisj_opp := hOpp p_pref hpref_len halg_a hna_d hpref_no_exc
      dsimp only at hdisj_opp
      rw [hp_pref_head, hp_pref_tail] at hdisj_opp
      have hdisj : ∀ z : M, z ∈ rm.splitF d (rm.endCut (rm.initPath q)) ⊔ E k →
          z ∈ N ⊔ E k → z ∈ E k := by
        intro z hz_d hz_N
        have hEk_eq : E k = rm.field (rm.initPath q) := congrArg rm.field hq_init.symm
        rw [hN_sup_Ek] at hz_N
        rw [hEk_eq] at hz_d hz_N ⊢
        exact hdisj_opp z hz_N hz_d
      have hs_bc := hs_d.base_change (le_sup_right : E k ≤ N ⊔ E k) hdisj
      have hpres := hs_bc.preservesSquares hm_d3
      have hsup_eq : E (k + 1) ⊔ (N ⊔ E k) = N ⊔ E (k + 1) := by
        rw [hE_succ]; ac_rfl
      rwa [hsup_eq] at hpres
    · right
      have hm_eq : m_d = 2 := by omega
      subst hm_eq
      obtain ⟨_, ⟨sq, hsq_mem, _, hsq2, hEk1_adj⟩, _⟩ := hs_d.quadratic_eq_and_sq_cases
      refine ⟨sq, hsq_mem, hsq2 ▸ hs_d.hΔE, ?_⟩
      exact sup_eq_adjoin_of_eq_adjoin (N := N) (hEmono k hk) hEk1_adj

/-- Residual cubic descent (§12.2 lines 3136–3178), packaging BOTH the available (`M` available in `R`)
and unavailable (`M` unavailable in `R`) cases cleanly for `JointWordInduction`! -/
theorem residual_cubic_descent {m₁ m₂ : Letter Label} {R : List (Letter Label)}
    (p : rm.Path (m₁ :: m₂ :: R)) (he3 : 3 ≤ 3)
    (hml : m₁.label = m₂.label) (hm : S.kind m₁.label = .nonquadric 3 he3)
    (hInd : IndAll rm (m₂ :: R).length)
    (hdisj₁ : ∀ z : M, z ∈ rm.splitF m₁ (rm.endCut (rm.headPath p)) →
      z ∈ rm.field (rm.tailPath p) →
      z ∈ rm.field (rm.headPath (rm.tailPath p)))
    {a₀ b w : M}
    (ha₀ : a₀ ∈ rm.field (rm.headPath p)) (ha₀_ne : a₀ ≠ 0)
    (hb : b ∈ rm.field (rm.tailPath (rm.tailPath p))) (hb_ne : b ≠ 0)
    (hw : w ∈ rm.field p) (heq : w ^ 2 = a₀ * b) :
    ∃ c ∈ rm.lineF (rm.endCut (rm.headPath p)), c ≠ 0 ∧ SqEq (rm.field (rm.headPath p)) a₀ c := by
  classical
  let p_pair_R : rm.Path (([m₁] ++ [m₂]) ++ R) := rm.castPath rfl p
  let p_pair : rm.Path [m₁, m₂] := rm.splitL p_pair_R
  have hp0_eq : rm.splitL (W₁ := [m₁]) (W₂ := [m₂]) p_pair = rm.headPath p :=
    (rm.split_assocL p_pair_R).symm
  have hp1_eq : rm.splitR (W₁ := [m₁]) (W₂ := [m₂]) p_pair = rm.headPath (rm.tailPath p) :=
    (rm.split_assocM p_pair_R).symm
  let p₀ := rm.headPath p
  let p₁ := rm.headPath (rm.tailPath p)
  let pR := rm.tailPath (rm.tailPath p)
  let L₁ := rm.endCut p₀
  let L₂ := rm.endCut p₁
  let P₀ := rm.field p₀
  let P₁ := rm.field p₁
  let E_R := rm.field pR
  have hsp₁_raw := rm.pair_nonquad_split p_pair 3 he3 hml hm
  have hsp₁ : SymSplitPair (rm.lineF L₁) P₀ P₁ (rm.splitF m₁ L₁) 3 (rm.signClass m₁.label L₁) := by
    simpa only [hp0_eq, hp1_eq] using hsp₁_raw
  have hEU_eq : rm.field (rm.tailPath p) = P₁ ⊔ E_R := rm.head_tail_field (rm.tailPath p)
  have hdisj₁' : ∀ z : M, z ∈ rm.splitF m₁ L₁ → z ∈ P₁ ⊔ E_R → z ∈ P₁ := by
    intro z hzN hzU; exact hdisj₁ z hzN (hEU_eq.symm ▸ hzU)
  have hfp_eq : rm.field p = (P₀ ⊔ P₁) ⊔ E_R := by
    rw [rm.head_tail_field p, hEU_eq, sup_assoc]
  have hL₂_eq : rm.endCut p_pair = L₂ := by
    rw [← rm.splitR_end (W₁ := [m₁]) (W₂ := [m₂]) p_pair, hp1_eq]
  have hL₁_eq_start_p1 : rm.startCut p₁ = L₁ := by
    rw [rm.headPath_start, ← rm.head_tail_mid p]
  have hkm₂ : S.kind m₂.label = .nonquadric 3 he3 := hml ▸ hm
  by_cases hav : AvailableAtFront S m₁.label R
  · -- Case 1: `M` is available in `R` -> `SymSplitPair.residual_cubic_available`!
    let V₁ : Set M :=
      { v : M | v ∈ rm.lineF L₁ ∧ v ≠ 0 ∧
        ∃ qs : List Label, qs.Nodup ∧
          (∀ A ∈ qs, S.kind A = .quadric ∧ S.Interch A m₁.label) ∧
          SqEq (rm.lineF L₁) v (signProd (fun A => rm.signClass A L₁) qs) }
    have hV_K : ∀ v ∈ V₁, v ∈ rm.lineF L₁ := fun _ hv => hv.1
    have hV_ne : ∀ v ∈ V₁, v ≠ 0 := fun _ hv => hv.2.1
    have hV_inv : ∀ v ∈ V₁, v⁻¹ ∈ V₁ := by
      rintro v ⟨hvK, hv0, qs, hqs_nd, hqs_spec, z, hzK, hz0, hv_eq⟩
      refine ⟨(rm.lineF L₁).inv_mem hvK, inv_ne_zero hv0, qs, hqs_nd, hqs_spec, ?_⟩
      have hp_mem : signProd (fun A => rm.signClass A L₁) qs ∈ rm.lineF L₁ :=
        rm.signProd_mem L₁ fun A hA => by rw [(hqs_spec A hA).1]; intro hc; cases hc
      have hp_ne : signProd (fun A => rm.signClass A L₁) qs ≠ 0 :=
        rm.signProd_ne L₁ fun A hA => by rw [(hqs_spec A hA).1]; intro hc; cases hc
      refine ⟨(z * signProd (fun A => rm.signClass A L₁) qs)⁻¹,
        (rm.lineF L₁).inv_mem ((rm.lineF L₁).mul_mem hzK hp_mem),
        inv_ne_zero (mul_ne_zero hz0 hp_ne), ?_⟩
      rw [hv_eq, inv_pow, mul_pow]
      field_simp [hz0, hp_ne]
    have hδ₂_mem : rm.signClass m₁.label L₂ ∈ P₁ :=
      rm.end_le p₁ (rm.signClass_mem m₁.label L₂ (by rw [hm]; intro hc; cases hc))
    have hδ₂_ne : rm.signClass m₁.label L₂ ≠ 0 :=
      rm.signClass_ne m₁.label L₂ (by rw [hm]; intro hc; cases hc)
    have hker : ∀ u ∈ P₁, u ≠ 0 → (∃ s ∈ P₁ ⊔ E_R, s ^ 2 = u) →
        ∃ v ∈ V₁, SqEq P₁ u v ∨ SqEq P₁ u (v * rm.signClass m₁.label L₂) := by
      intro u huP₁ hu0 ⟨s, hs_mem, hs2⟩
      have hmk := hInd.2.2.2.1 (rm.tailPath p) 3 he3 le_rfl hkm₂ u huP₁ hu0 ⟨s, hEU_eq.symm ▸ hs_mem, hs2⟩
      have hmk3 := hmk.2.1 (hml ▸ hav) rfl
      have htrans_span : ∀ x : M, InQuadSpan S (fun A => rm.signClass A L₂) P₁ R x →
          ∃ v ∈ V₁, SqEq P₁ x v := by
        rintro x ⟨qs, hqs_nd, hqs_spec, hsq⟩
        have hqs_inter : ∀ A ∈ qs, S.kind A = .quadric ∧ S.Interch A m₁.label := by
          intro A hA
          have ⟨hAq, hAav⟩ := hqs_spec A hA
          have hne : A ≠ m₁.label := by intro hAm; rw [hAm, hm] at hAq; cases hAq
          exact ⟨hAq, available_pairwise_interch S hne hAav hav⟩
        have hqs_alg : ∀ A ∈ qs, S.kind A ≠ .nonalgebraic := fun A hA => by
          rw [(hqs_inter A hA).1]; intro hc; cases hc
        have htr := rm.interch_signProd_transport p₁ hqs_alg
          (fun A hA => hml ▸ (hqs_inter A hA).2)
        rw [hL₁_eq_start_p1] at htr
        let v := signProd (fun A => rm.signClass A L₁) qs
        have hvV : v ∈ V₁ := ⟨rm.signProd_mem L₁ hqs_alg, rm.signProd_ne L₁ hqs_alg,
          qs, hqs_nd, hqs_inter, sqEq_refl _ _⟩
        exact ⟨v, hvV, sqEq_trans hsq (sqEq_symm htr)⟩
      rcases hmk3 with h1 | h2
      · obtain ⟨v, hvV, hsq⟩ := htrans_span u h1
        exact ⟨v, hvV, Or.inl hsq⟩
      · rw [← hml] at h2
        obtain ⟨v, hvV, hsq⟩ := htrans_span (u * rm.signClass m₁.label L₂) h2
        refine ⟨v, hvV, Or.inr ?_⟩
        have h1 := sqEq_mul hsq (sqEq_refl P₁ (rm.signClass m₁.label L₂))
        have h2' : SqEq P₁ u (u * rm.signClass m₁.label L₂ * rm.signClass m₁.label L₂) := by
          refine ⟨(rm.signClass m₁.label L₂)⁻¹, P₁.inv_mem hδ₂_mem, inv_ne_zero hδ₂_ne, ?_⟩
          field_simp [hδ₂_ne]
        exact sqEq_trans h2' h1
    have hnorm_not_mem : ∀ (ρ₁ : Perm (Fin 3) →* (↥(rm.splitF m₁ L₁) ≃+* ↥(rm.splitF m₁ L₁))),
        (∀ z : ↥(rm.splitF m₁ L₁), (∀ σ : Perm (Fin 3), ρ₁ σ z = z) → (z : M) ∈ rm.lineF L₁) →
        (∀ z : ↥(rm.splitF m₁ L₁), (z : M) ∈ rm.lineF L₁ → ∀ σ : Perm (Fin 3), ρ₁ σ z = z) →
        (∀ z : ↥(rm.splitF m₁ L₁), (z : M) ∈ P₀ ↔ ρ₁ (swap 1 2) z = z) →
        (∀ z : ↥(rm.splitF m₁ L₁), (z : M) ∈ P₁ ↔ ρ₁ (swap 0 2) z = z) →
        ∀ v ∈ V₁, ∀ t ∈ rm.lineF L₁,
          (cubicNorm (M := ↥(rm.splitF m₁ L₁)) ρ₁ ⟨rm.signClass m₁.label L₂, hsp₁.hP₁N hδ₂_mem⟩ : M) ≠
            v * t ^ 2 := by
      have htest_raw := rm.cubic_norm_test p_pair he3 hml hm
      dsimp only at htest_raw
      rw [hp0_eq, hp1_eq, hL₂_eq] at htest_raw
      intro ρ₁ hfixK hKfix hP₀_iff hP₁_iff v ⟨_, _, qs, hqs_nd, hqs_spec, z, hzK, _, hv_eq⟩ t htK heqN
      have hbad := htest_raw ρ₁ hfixK hKfix hP₀_iff hP₁_iff qs hqs_nd hqs_spec (hsp₁.hP₁N hδ₂_mem)
        (z * t) ((rm.lineF L₁).mul_mem hzK htK)
      apply hbad
      rw [heqN, hv_eq]; ring
    exact hsp₁.residual_cubic_available hdisj₁' ha₀ ha₀_ne hb hb_ne
      (hfp_eq ▸ hw) heq hδ₂_mem V₁ hV_K hV_ne hV_inv hker hnorm_not_mem
  · -- Case 2: `M` is unavailable in `R` -> move all available quadrics of `R` to the front!
    let Qs_lbl : List Label :=
      (R.map Letter.label).dedup.filter (fun q => decide (S.kind q = .quadric ∧ AvailableAtFront S q R))
    have hQs_nd : Qs_lbl.Nodup := (List.nodup_dedup _).filter _
    have hQs_iff : ∀ q : Label, q ∈ Qs_lbl ↔ S.kind q = .quadric ∧ AvailableAtFront S q R := by
      intro q
      simp only [Qs_lbl, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨mem_map_label_of_availableAtFront S h.2, h⟩
    obtain ⟨Qs, R', hswR, hQs_map⟩ := bring_available_to_front S hQs_nd (fun q hq => ((hQs_iff q).mp hq).2)
    let p_m2_sw : rm.Path (m₂ :: (Qs ++ R')) := rm.swapTail hswR (rm.tailPath p)
    have hp1_sw : rm.headPath p_m2_sw = p₁ := rm.swapTail_head hswR (rm.tailPath p)
    have hER_sw : rm.field (rm.tailPath p_m2_sw) = E_R := rm.swapTail_tail_field hswR (rm.tailPath p)
    let pQsR' : rm.Path (Qs ++ R') := rm.tailPath p_m2_sw
    let pQs : rm.Path Qs := rm.splitL pQsR'
    let pR' : rm.Path R' := rm.splitR pQsR'
    have hER_split : E_R = rm.field pQs ⊔ rm.field pR' := by
      rw [← hER_sw, rm.split_field pQsR']
    have hpQs_start : rm.startCut pQs = L₂ := by
      rw [rm.splitL_start, ← rm.head_tail_mid p_m2_sw, hp1_sw]
    have hs₂ : SymSplit (rm.lineF L₂) P₁ (rm.splitF m₂ L₂) 3 (rm.signClass m₂.label L₂) := by
      have hs := rm.single_alg_split_right p₁ (by rw [hkm₂]; intro hc; cases hc)
      rwa [hkm₂] at hs
    let G : ℕ → Subfield M := fun k => rm.field (takePath rm pQs k)
    have hG0 : G 0 = rm.lineF L₂ := by
      dsimp only [G]; rw [takePath_zero_field, hpQs_start]
    have hGfull : G Qs.length = rm.field pQs := takePath_full_field rm pQs
    have hQs_inter : ∀ x ∈ Qs, ∀ y ∈ Qs, x.label ≠ y.label → S.Interch x.label y.label := by
      intro x hx y hy hne
      have hx' : x.label ∈ Qs_lbl := hQs_map ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
      have hy' : y.label ∈ Qs_lbl := hQs_map ▸ List.mem_map.mpr ⟨y, hy, rfl⟩
      exact available_pairwise_interch S hne ((hQs_iff _).mp hx').2 ((hQs_iff _).mp hy').2
    have hQs_quad : ∀ x ∈ Qs, S.kind x.label = .quadric := fun x hx =>
      ((hQs_iff _).mp (hQs_map ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)).1
    have hGstep : ∀ k < Qs.length, ∃ rk : M, rk ^ 2 ∈ rm.lineF L₂ ∧
        let _ : Algebra (↥(G k)) M := RingHom.toAlgebra (G k).subtype
        G (k + 1) = (IntermediateField.adjoin (↥(G k)) ({rk} : Set M)).toSubfield := by
      intro k hk
      let qk : rm.Path (Qs.take k ++ [Qs[k]]) :=
        rm.castPath (List.take_succ_eq_append_getElem hk) (takePath rm pQs (k + 1))
      have hqk_init : rm.initPath qk = takePath rm pQs k := takePath_succ_split rm pQs hk
      have hGk1 : G (k + 1) = G k ⊔ rm.field (rm.lastPath qk) := by
        have h1 : G (k + 1) = rm.field qk := by dsimp only [G, qk]; rw [rm.field_castPath]
        rw [h1, rm.init_last_field qk, hqk_init]
      have hq_kind : S.kind (Qs[k]).label = .quadric := hQs_quad Qs[k] (List.getElem_mem hk)
      have hs_qk := rm.single_alg_split (rm.lastPath qk) (by rw [hq_kind]; intro hc; cases hc)
      rw [hq_kind] at hs_qk
      obtain ⟨_, ⟨dk, hdk_mem, _, hdk2, hlast_adj⟩, _⟩ := hs_qk.quadratic_eq_and_sq_cases
      have hinter_take : ∀ x ∈ Qs.take k, S.Interch (Qs[k]).label x.label := by
        intro x hx
        have hne : (Qs[k]).label ≠ x.label := by
          intro heq
          have hnd_map : (Qs.map Letter.label).Nodup := hQs_map ▸ hQs_nd
          have htake_drop : Qs = Qs.take k ++ Qs[k] :: Qs.drop (k + 1) := by
            conv_lhs => rw [← List.take_append_drop k Qs, List.drop_eq_getElem_cons hk]
          rw [htake_drop, List.map_append, List.map_cons, List.nodup_append] at hnd_map
          exact hnd_map.2.2 x.label (List.mem_map.mpr ⟨x, hx, rfl⟩) (Qs[k]).label List.mem_cons_self heq.symm
        exact hQs_inter Qs[k] (List.getElem_mem hk) x (List.mem_of_mem_take hx) hne
      have htr := rm.interch_sign_transport_path (takePath rm pQs k)
        (by rw [hq_kind]; intro hc; cases hc) hinter_take
      rw [takePath_start, hpQs_start, ← hqk_init, rm.init_last_mid qk] at htr
      obtain ⟨z, hzGk, hz0, hz_eq⟩ := sqEq_symm htr
      have hzGk' : z ∈ G k := by
        change z ∈ rm.field (takePath rm pQs k)
        rwa [hqk_init] at hzGk
      let rk : M := dk / z
      refine ⟨rk, ?_, ?_⟩
      · have hrk2 : rk ^ 2 = rm.signClass (Qs[k]).label L₂ := by
          dsimp only [rk]
          rw [div_pow, hdk2, hz_eq]
          field_simp [hz0]
        rw [hrk2]
        exact rm.signClass_mem (Qs[k]).label L₂ (by rw [hq_kind]; intro hc; cases hc)
      · let _ : Algebra (↥(G k)) M := RingHom.toAlgebra (G k).subtype
        have hL_le_Gk : rm.lineF (rm.startCut (rm.lastPath qk)) ≤ G k := by
          rw [← rm.init_last_mid qk, hqk_init]; exact rm.end_le _
        have hGk1_dk : G (k + 1) = (IntermediateField.adjoin (↥(G k)) ({dk} : Set M)).toSubfield := by
          rw [hGk1]
          have hsup := sup_eq_adjoin_of_eq_adjoin (N := G k) hs_qk.hEH hlast_adj
          rw [sup_eq_left.mpr hL_le_Gk] at hsup
          exact hsup
        rw [hGk1_dk]
        apply le_antisymm
        · rw [IntermediateField.adjoin_toSubfield]
          rw [Subfield.closure_le]
          rintro x (⟨r, rfl⟩ | hx)
          · exact IntermediateField.algebraMap_mem _ r
          · rw [Set.mem_singleton_iff.mp hx]
            have hdk_eq : dk = z * rk := by dsimp only [rk]; field_simp [hz0]
            rw [hdk_eq]
            exact (IntermediateField.adjoin (↥(G k)) ({rk} : Set M)).mul_mem
              (IntermediateField.algebraMap_mem _ (⟨z, hzGk'⟩ : ↥(G k)))
              (IntermediateField.subset_adjoin (↥(G k)) _ (Set.mem_singleton rk))
        · rw [IntermediateField.adjoin_toSubfield]
          rw [Subfield.closure_le]
          rintro x (⟨r, rfl⟩ | hx)
          · exact IntermediateField.algebraMap_mem _ r
          · rw [Set.mem_singleton_iff.mp hx]
            exact (IntermediateField.adjoin (↥(G k)) ({dk} : Set M)).div_mem
              (IntermediateField.subset_adjoin (↥(G k)) _ (Set.mem_singleton dk))
              (IntermediateField.algebraMap_mem _ (⟨z, hzGk'⟩ : ↥(G k)))
    have hGpres : ∀ k < Qs.length, PreservesSquares (G k) (G k ⊔ P₁) := by
      intro k hk
      have htk : (Qs ++ R').take k = Qs.take k := List.take_append_of_le_length hk.le
      let pk : rm.Path (m₂ :: Qs.take k) :=
        rm.castPath (congrArg (m₂ :: ·) htk) (takePath rm p_m2_sw (k + 1))
      have hct := takePath_cons_head_tail rm p_m2_sw k
      have hpk_head : rm.headPath pk = p₁ := by
        have h1 := castPath_splitL rm (W₁ := [m₂]) (W₁' := [m₂]) rfl htk (takePath rm p_m2_sw (k + 1))
        exact h1.trans (hct.1.trans hp1_sw)
      have hpk_tail_fd : rm.field (rm.tailPath pk) = G k := by
        have h1 := castPath_splitR rm (W₁ := [m₂]) (W₁' := [m₂]) rfl htk (takePath rm p_m2_sw (k + 1))
        have h2 : rm.tailPath pk = takePath rm pQs k :=
          h1.trans ((congrArg (rm.castPath htk) hct.2).trans (takePath_append_of_le rm pQsR' hk.le))
        rw [h2]
      have hlen_pk : (m₂ :: Qs.take k).length ≤ (m₂ :: R).length := by
        have hlen_sw := swapEquiv_length S hswR
        simp only [List.length_cons, List.length_take, List.length_append] at hlen_sw ⊢
        omega
      have hnot_av_k : ¬ AvailableAtFront S m₂.label (Qs.take k) := by
        intro havk
        have hmem := mem_map_label_of_availableAtFront S havk
        obtain ⟨x, hx, hxm⟩ := List.mem_map.mp hmem
        have hxq := hQs_quad x (List.mem_of_mem_take hx)
        rw [hxm, hkm₂] at hxq; cases hxq
      have hs_pk := (hInd.2.1 pk hlen_pk (by rw [hkm₂]; intro hc; cases hc)).1 hnot_av_k
      have h3le : 3 ≤ (S.kind m₂.label).algDeg := by rw [hkm₂]; exact le_rfl
      have hpres := hs_pk.1.preservesSquares h3le
      have hpk_fd : rm.field pk = P₁ ⊔ G k := by
        rw [rm.head_tail_field pk, hpk_head, hpk_tail_fd]
      rw [hpk_tail_fd, hpk_fd, sup_comm P₁ (G k)] at hpres
      exact hpres
    have hlen_sw : Qs.length + R'.length = R.length := by
      rw [← List.length_append, ← swapEquiv_length S hswR]
    have hno_exc : ∀ k (hk : k < R'.length),
        ¬ (m₂.label = R'[k].label ∧ ∀ x ∈ Qs ++ R'.take k, S.Interch m₂.label x.label) := by
      intro k hk ⟨hmlk, hinter⟩
      apply hav
      rw [swapEquiv_available_iff S hswR, availableAtFront_iff_canMoveFront]
      refine ⟨Qs ++ R'.take k, R'[k], R'.drop (k + 1), ?_, (hml.trans hmlk).symm, fun y hy => hml ▸ hinter y hy⟩
      rw [List.append_assoc]
      congr 1
      conv_lhs => rw [← List.take_append_drop k R', List.drop_eq_getElem_cons hk]
    have hInd_len : Qs.length + R'.length ≤ (m₂ :: R).length := by simp [hlen_sw]
    have hOpp_len : 1 + Qs.length + R'.length ≤ (m₂ :: R).length := by simp; omega
    obtain ⟨E, hE0, hEfull, hEmono, hEsteps⟩ :=
      build_admissible_tower rm p_m2_sw (by rw [hkm₂]; intro hc; cases hc)
        (fun q hq => hInd.1 q (hq.trans hInd_len))
        (fun q hq => hInd.2.1 q (hq.trans hInd_len))
        (fun q hq => hInd.2.2.1 q (hq.trans hOpp_len))
        hno_exc
    dsimp only at hE0 hEfull hEsteps
    rw [hp1_sw] at hEsteps
    rw [← hGfull] at hE0
    have hER_eq : E R'.length = E_R := hEfull.trans hER_split.symm
    have hdisj₂_raw := (hInd.2.1 (rm.tailPath p) le_rfl (by rw [hkm₂]; intro hc; cases hc)).1 (hml ▸ hav)
    have hdisj₂ : ∀ z : M, z ∈ rm.splitF m₂ L₂ → z ∈ E R'.length → z ∈ rm.lineF L₂ := by
      intro z hzN hzE
      rw [hER_eq] at hzE
      exact hdisj₂_raw.2 z hzN hzE
    have hu_class : ∀ u ∈ P₁, u ≠ 0 → (∃ s ∈ P₁ ⊔ E R'.length, s ^ 2 = u) →
        ∃ β₂ ∈ rm.lineF L₂, β₂ ≠ 0 ∧ (∃ s' ∈ G Qs.length, s' ^ 2 = β₂) ∧ SqEq P₁ u β₂ := by
      intro u huP₁ hu0 ⟨s, hs_mem, hs2⟩
      rw [hER_eq, ← hEU_eq] at hs_mem
      have hmk := (hInd.2.2.2.1 (rm.tailPath p) 3 he3 le_rfl hkm₂ u huP₁ hu0 ⟨s, hs_mem, hs2⟩).1 (hml ▸ hav)
      obtain ⟨qs, hqs_nd, hqs_spec, hsq⟩ := hmk
      have hqs_alg : ∀ A ∈ qs, S.kind A ≠ .nonalgebraic := fun A hA => by
        rw [(hqs_spec A hA).1]; intro hc; cases hc
      refine ⟨signProd (fun A => rm.signClass A L₂) qs, rm.signProd_mem L₂ hqs_alg,
        rm.signProd_ne L₂ hqs_alg, ?_, hsq⟩
      have hspan_Qs : InQuadSpan S (fun A => rm.signClass A (rm.startCut pQs))
          (rm.lineF (rm.startCut pQs)) Qs (signProd (fun A => rm.signClass A L₂) qs) := by
        rw [hpQs_start]
        refine ⟨qs, hqs_nd, fun A hA => ?_, sqEq_refl _ _⟩
        have hAq := (hqs_spec A hA).1
        have hAmem : A ∈ Qs.map Letter.label := hQs_map.symm ▸ (hQs_iff A).mpr (hqs_spec A hA)
        obtain ⟨x, hxQs, hxl⟩ := List.mem_map.mp hAmem
        exact ⟨hAq, hxl ▸ availableAtFront_of_pairwise_interch S (hQs_map ▸ hQs_nd) hQs_inter hxQs⟩
      have hsq_Qs := rm.inQuadSpan_to_square pQs hspan_Qs
      rw [hGfull]
      exact hsq_Qs
    have hno_self : ¬ ∃ c₂ ∈ rm.lineF L₂, c₂ ≠ 0 ∧ SqEq P₁ (rm.signClass m₁.label L₁) c₂ := by
      rintro ⟨c₂, hc₂, hc₂0, hsq⟩
      exact rm.no_self_transfer p₁ hkm₂ ⟨c₂, hc₂, hc₂0, by rwa [hL₁_eq_start_p1, ← hml]⟩
    have hdisj₁'' : ∀ z : M, z ∈ rm.splitF m₁ L₁ → z ∈ P₁ ⊔ E R'.length → z ∈ P₁ := by
      intro z hzN hzU
      rw [hER_eq] at hzU
      exact hdisj₁' z hzN hzU
    exact hsp₁.residual_cubic_unavailable hs₂ hG0 hGstep hGpres hE0 hEmono
      (by
        intro k hk
        have hstep := hEsteps k hk
        rwa [← hGfull] at hstep)
      hdisj₁'' hdisj₂ ha₀ ha₀_ne (hER_eq.symm ▸ hb) hb_ne
      (by rw [hER_eq]; exact hfp_eq ▸ hw) heq hu_class hno_self

/-- Assertion 0 at length `N + 1` (`NonalgFreeAt`, §13.4 + §18.1). -/
theorem step_nonalgFree (N : ℕ) (hInd : IndAll rm N)
    (h_two_nonalg :
      ∀ {a c : Letter Label} {I : List (Letter Label)} (p : rm.Path (a :: (I ++ [c]))),
        (a :: (I ++ [c])).length = N + 1 →
        S.kind a.label = .nonalgebraic → S.kind c.label = .nonalgebraic →
        FreeOver (rm.lineF (rm.endCut (rm.headPath p))) (rm.field (rm.headPath p)) (rm.field (rm.tailPath p))) :
    NonalgFreeAt rm (N + 1) := by
  intro a U p hlen hna
  by_cases hleN : (a :: U).length ≤ N
  · exact hInd.1 p hleN hna
  · have heqN : (a :: U).length = N + 1 := by omega
    rcases list_eq_nil_or_append_singleton U with rfl | ⟨I, c, rfl⟩
    · exact (indAll_one rm).1 p (by simp) hna
    · by_cases hna_c : S.kind c.label = .nonalgebraic
      · exact h_two_nonalg p heqN hna hna_c
      · let p_ic : rm.Path (([a] ++ I) ++ [c]) := rm.castPath (List.append_assoc [a] I [c]).symm p
        let p_aI : rm.Path (a :: I) := rm.splitL p_ic
        let p_c : rm.Path [c] := rm.splitR p_ic
        obtain ⟨hhead, htail_I, hlast_c⟩ := cons_append_split rm p
        have hlen_aI : (a :: I).length ≤ N := by simp at heqN ⊢; omega
        have hfree_I := hInd.1 p_aI hlen_aI hna
        rw [hhead, htail_I] at hfree_I
        have hs_c := rm.single_alg_split p_c hna_c
        have hL₂_le : rm.lineF (rm.startCut p_c) ≤ rm.field (rm.initPath (rm.tailPath p)) := by
          dsimp only [p_c]
          rw [hlast_c, ← rm.init_last_mid (rm.tailPath p)]
          exact rm.end_le _
        have halg_Hc : let _ : Algebra (↥(rm.lineF (rm.startCut p_c))) M :=
            RingHom.toAlgebra (rm.lineF (rm.startCut p_c)).subtype
            ∀ x : M, x ∈ rm.field p_c → IsAlgebraic (↥(rm.lineF (rm.startCut p_c))) x :=
          fun x hx => isAlgebraic_of_symSplit hs_c x (hs_c.hHN hx)
        have hEU_eq : rm.field (rm.tailPath p) = rm.field (rm.initPath (rm.tailPath p)) ⊔ rm.field p_c := by
          dsimp only [p_c]
          rw [rm.init_last_field (rm.tailPath p), hlast_c]
        rw [hEU_eq]
        exact hfree_I.algebraic_ext le_sup_left (isAlgebraic_sup_of_base hL₂_le halg_Hc)

/-- Helper for Assertion 1 at length `N + 1`: extending `SymSplit` of `a` across a final letter `d`
when `a :: (V ++ [d])` does not hit the `OppEndsAt` exception. -/
private theorem extend_algSplit_right (N : ℕ)
    (hFree : NonalgFreeAt rm N) (hOpp : OppEndsAt rm (N + 1))
    {a d : Letter Label} {V : List (Letter Label)} (q : rm.Path (a :: (V ++ [d])))
    (hq_len : (a :: (V ++ [d])).length = N + 1)
    (halg_a : S.kind a.label ≠ .nonalgebraic)
    (hno_exc : ¬ (a.label = d.label ∧ ∀ x ∈ V, S.Interch a.label x.label))
    {m : ℕ} {Δ : M}
    (sV : SymSplit (rm.field (rm.initPath (rm.tailPath q)))
      (rm.field (rm.headPath q) ⊔ rm.field (rm.initPath (rm.tailPath q)))
      (rm.splitF a (rm.endCut (rm.headPath q)) ⊔ rm.field (rm.initPath (rm.tailPath q))) m Δ) :
    SymSplit (rm.field (rm.tailPath q)) (rm.field q)
      (rm.splitF a (rm.endCut (rm.headPath q)) ⊔ rm.field (rm.tailPath q)) m Δ ∧
    ∀ z : M, z ∈ rm.splitF a (rm.endCut (rm.headPath q)) ⊔ rm.field (rm.initPath (rm.tailPath q)) →
      z ∈ rm.field (rm.tailPath q) → z ∈ rm.field (rm.initPath (rm.tailPath q)) := by
  let L₁ := rm.endCut (rm.headPath q)
  let pV := rm.initPath (rm.tailPath q)
  let p_d := rm.lastPath (rm.tailPath q)
  let E_V := rm.field pV
  let E_Vd := rm.field (rm.tailPath q)
  have hEVd_split : E_Vd = E_V ⊔ rm.field p_d := rm.init_last_field (rm.tailPath q)
  have hEV_le : E_V ≤ E_Vd := by rw [hEVd_split]; exact le_sup_left
  have hdisj : ∀ z : M, z ∈ rm.splitF a L₁ ⊔ E_V → z ∈ E_Vd → z ∈ E_V := by
    by_cases hna_d : S.kind d.label = .nonalgebraic
    · let qrev : rm.Path (Letter.rev S d :: wordRev S V) :=
        rm.castPath (wordRev_append S V [d]) (rm.rev (rm.tailPath q))
      have hsp := rev_init_last rm (rm.tailPath q)
      have hlen_rev : (Letter.rev S d :: wordRev S V).length ≤ N := by simp at hq_len ⊢; omega
      have hfree := hFree qrev hlen_rev (by simpa using hna_d)
      have hhd : rm.field (rm.headPath qrev) = rm.field p_d := by
        rw [hsp.1]
        exact rev_singleton_field rm p_d
      have htl : rm.field (rm.tailPath qrev) = E_V := by
        rw [hsp.2, rm.rev_field]
      rw [hhd, htl] at hfree
      have hreg := hfree.regular_sup
      have hsup_eq : rm.field p_d ⊔ E_V = E_Vd := by rw [hEVd_split, sup_comm]
      rw [hsup_eq] at hreg
      exact sV.disj_of_regular hreg
    · have hopp := hOpp q hq_len.le halg_a hna_d hno_exc
      dsimp only at hopp
      have hs_d := rm.single_alg_split p_d hna_d
      have hHd_le : rm.field p_d ≤ rm.splitF d (rm.endCut pV) := by
        rw [rm.init_last_mid (rm.tailPath q)]
        exact hs_d.hHN
      have hEVd_le : E_Vd ≤ rm.splitF d (rm.endCut pV) ⊔ E_V := by
        rw [hEVd_split, sup_comm]
        exact sup_le_sup_right hHd_le E_V
      exact fun z hzN hzE => hopp z hzN (hEVd_le hzE)
  have hs_bc := sV.base_change hEV_le hdisj
  have h1 : (rm.field (rm.headPath q) ⊔ E_V) ⊔ E_Vd = rm.field q := by
    rw [sup_assoc, sup_eq_right.mpr hEV_le, ← rm.head_tail_field q]
  have h2 : (rm.splitF a L₁ ⊔ E_V) ⊔ E_Vd = rm.splitF a L₁ ⊔ E_Vd := by
    rw [sup_assoc, sup_eq_right.mpr hEV_le]
  rw [h1, h2] at hs_bc
  exact ⟨hs_bc, hdisj⟩

/-- Assertion 1 at length `N + 1` (`AlgSplitAt`, §§12.2, 13.4). -/
theorem step_algSplit (N : ℕ)
    (hFree : NonalgFreeAt rm N) (hAlg : AlgSplitAt rm N) (hOpp : OppEndsAt rm (N + 1)) :
    AlgSplitAt rm (N + 1) := by
  intro a U p hlen halg
  by_cases hleN : (a :: U).length ≤ N
  · exact hAlg p hleN halg
  · have heqN : (a :: U).length = N + 1 := by omega
    rcases list_eq_nil_or_append_singleton U with rfl | ⟨I, c, rfl⟩
    · exact (indAll_one rm).2.1 p (by simp) halg
    · constructor
      · intro hnotav
        have hnotav_I : ¬ AvailableAtFront S a.label I := fun h =>
          hnotav (availableAtFront_append_left S h)
        have hno_exc : ¬ (a.label = c.label ∧ ∀ x ∈ I, S.Interch a.label x.label) := by
          rintro ⟨hac, hinter⟩
          apply hnotav
          rw [availableAtFront_iff_canMoveFront]
          exact ⟨I, c, [], rfl, hac.symm, hinter⟩
        let p_ic : rm.Path (([a] ++ I) ++ [c]) := rm.castPath (List.append_assoc [a] I [c]).symm p
        let p_aI : rm.Path (a :: I) := rm.splitL p_ic
        obtain ⟨hhead, htail, _⟩ := cons_append_split rm p
        have hlen_I : (a :: I).length ≤ N := by simp at heqN ⊢; omega
        obtain ⟨hsI, hdisjI⟩ := (hAlg p_aI hlen_I halg).1 hnotav_I
        rw [rm.head_tail_field p_aI, hhead, htail] at hsI
        rw [hhead, htail] at hdisjI
        obtain ⟨hs_full, hdisj_full⟩ := extend_algSplit_right rm N hFree hOpp p heqN halg hno_exc hsI
        refine ⟨hs_full, fun z hzN hzE => hdisjI z hzN (hdisj_full z (le_sup_left (a := rm.splitF a _) (b := _) hzN) hzE)⟩
      · intro hav
        have hnotq : S.kind a.label ≠ .quadric := fun hq =>
          not_available_quadric_of_reduced S (rm.reduced p) hq hav
        have hkind : ∃ (e : ℕ) (he : 3 ≤ e), S.kind a.label = .nonquadric e he := by
          cases hk : S.kind a.label with
          | quadric => exact absurd hk hnotq
          | nonalgebraic => exact absurd hk halg
          | nonquadric e he => exact ⟨e, he, rfl⟩
        obtain ⟨e, he, hka⟩ := hkind
        have hfor_any : ∀ (a' : Letter Label) (R : List (Letter Label))
            (hsw : SwapEquiv S (I ++ [c]) (a' :: R)), a'.label = a.label →
            SymSplit (rm.field (rm.tailPath p)) (rm.field p)
              (rm.splitF a (rm.endCut (rm.headPath p)) ⊔ rm.field (rm.tailPath p)) (e - 1)
              (rm.signClass a.label (rm.endCut (rm.headPath p))) ∧
            ∀ z : M, z ∈ rm.splitF a (rm.endCut (rm.headPath p)) → z ∈ rm.field (rm.tailPath p) →
              z ∈ rm.field (rm.headPath (rm.tailPath (rm.swapTail hsw p))) := by
          intro a' R hsw ha'
          let q : rm.Path (a :: a' :: R) := rm.swapTail hsw p
          have hq_head : rm.headPath q = rm.headPath p := rm.swapTail_head hsw p
          have hq_tail_fd : rm.field (rm.tailPath q) = rm.field (rm.tailPath p) := rm.swapTail_tail_field hsw p
          have hq_fd : rm.field q = rm.field p := rm.swapTail_field hsw p
          have hq_len : (a :: a' :: R).length = N + 1 := by
            have := swapEquiv_length S hsw
            simp only [List.length_cons, List.length_append] at this heqN ⊢; omega
          rcases list_eq_nil_or_append_singleton R with rfl | ⟨R', d, rfl⟩
          · have hsp := rm.pair_nonquad_split q e he ha'.symm hka
            have hres := hsp.residual
            have htail_eq : rm.tailPath q = rm.headPath (rm.tailPath q) :=
              (rm.splitL_nil (W := [a']) (rm.tailPath q)).symm
            have hEU_eq : rm.field (rm.tailPath p) = rm.field (rm.headPath (rm.tailPath q)) := by
              rw [← hq_tail_fd]
              exact congrArg rm.field htail_eq
            have hsp_eq : rm.splitF a (rm.endCut (rm.headPath q)) ⊔ rm.field (rm.tailPath q) =
                rm.splitF a (rm.endCut (rm.headPath q)) :=
              sup_eq_left.mpr hsp.hP₁N
            refine ⟨?_, fun z _ hz => hEU_eq ▸ hz⟩
            rw [← hq_head, ← hq_tail_fd, ← hq_fd, rm.head_tail_field q, hsp_eq]
            exact hres
          · have hno_exc : ¬ (a.label = d.label ∧ ∀ x ∈ a' :: R', S.Interch a.label x.label) := by
              rintro ⟨_, hinter⟩
              exact S.interch_irrefl a.label (ha' ▸ hinter a' List.mem_cons_self)
            let q' : rm.Path (a :: ((a' :: R') ++ [d])) := q
            let q_id : rm.Path (([a] ++ (a' :: R')) ++ [d]) :=
              rm.castPath (List.append_assoc [a] (a' :: R') [d]).symm q'
            let q_init : rm.Path (a :: a' :: R') := rm.splitL q_id
            obtain ⟨hqi_head, hqi_tail, _⟩ := cons_append_split rm q'
            have hav_init : AvailableAtFront S a.label (a' :: R') :=
              ⟨a' :: R', swapEquiv_refl S _, a', R', rfl, ha'⟩
            have hlen_qi : (a :: a' :: R').length ≤ N := by simp at hq_len ⊢; omega
            obtain ⟨e', he', hka', hsI, hdisjI⟩ := (hAlg q_init hlen_qi halg).2 hav_init
            have hee' : e' = e := by rw [hka] at hka'; injection hka' with h; exact h.symm
            subst hee'
            rw [rm.head_tail_field q_init, hqi_head, hqi_tail] at hsI
            obtain ⟨hs_full, hdisj_full⟩ := extend_algSplit_right rm N hFree hOpp q' hq_len halg hno_exc hsI
            refine ⟨?_, ?_⟩
            · rwa [hq_head, hq_tail_fd, hq_fd] at hs_full
            · intro z hzN hzE
              have hz_init : z ∈ rm.field (rm.initPath (rm.tailPath q')) :=
                hdisj_full z (le_sup_left (a := rm.splitF a _) (b := _) (hq_head.symm ▸ hzN)) (hq_tail_fd.symm ▸ hzE)
              have hdisj0 := hdisjI a' R' (swapEquiv_refl S (a' :: R')) ha' z
                (hqi_head.symm ▸ hq_head.symm ▸ hzN) (hqi_tail.symm ▸ hz_init)
              have hP₁_eq : rm.field (rm.headPath (rm.tailPath (rm.swapTail (swapEquiv_refl S _) q_init))) =
                  rm.field (rm.headPath (rm.tailPath q)) := by
                rw [rm.swapTail_refl, hqi_tail]
                have hcs := (cons_append_split rm (rm.tailPath q')).1
                exact congrArg rm.field hcs
              rwa [hP₁_eq] at hdisj0
        obtain ⟨W', hswW, a', R, rfl, ha'⟩ := hav
        refine ⟨e, he, hka, (hfor_any a' R hswW ha').1, fun a'' R'' hsw'' ha'' => (hfor_any a'' R'' hsw'' ha'').2⟩

end TowersAndBaseCases

end Ivrii.Formal
