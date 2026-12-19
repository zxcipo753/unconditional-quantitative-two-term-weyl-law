module

public import TwoTermWeylLawLean.R9Ivrii.AppendixA.ChartOrder
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetry, Polarization, Big-O Jet Matching, and 1-Jet Agreement

Provides reusable analytic tools for `ShortReturns`, `DoubleReturns`, and `JetDecision`:
1. Full permutation symmetry of `iteratedFDeriv ℝ k f x` for `ContDiffAt ℝ k f x`.
2. Finset polarization identity: a symmetric `k`-multilinear map vanishing on the diagonal is `0`.
3. `iteratedFDeriv ℝ k f x (fun _ => w) = iteratedDeriv k (fun t => f (x + t • w)) 0`.
4. Big-O / Little-o jet matching: `f(y) = O(‖y - x‖^{k+1}) → VanishesThrough k f x`,
   and `f(x + t•w) = t^k • c + o(t^k)` (`c ≠ 0`) `→ iteratedFDeriv ℝ k f x ≠ 0`.
5. `Agree1 f g` (`f 0 = g 0 ∧ deriv f 0 = deriv g 0`) with algebraic closure lemmas.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Asymptotics
open scoped ContDiff RealInnerProductSpace

namespace Ivrii.AppendixA

/-! ## 1. Permutation symmetry and polarization of `iteratedFDeriv` -/

universe u

private lemma iteratedFDeriv_swap_adj {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ∀ (k : ℕ) {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {f : X → Z} {x : X}, ContDiffAt ℝ k f x →
      ∀ (i : ℕ) (hi : i + 1 < k) (v : Fin k → X),
        iteratedFDeriv ℝ k f x (v ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) =
          iteratedFDeriv ℝ k f x v := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ i hi; omega
  | succ k ih =>
    intro Z _ _ f x hf i hi v
    by_cases hlt : i + 1 < k
    · -- Swap inside `Fin.init v`: peel last coordinate via `iteratedFDeriv_succ_apply_right`
      have hfd : ContDiffAt ℝ k (fderiv ℝ f) x :=
        hf.fderiv_right (m := (k : ℕ∞ω)) (by norm_cast)
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
      have hlast : (v ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) (Fin.last k) = v (Fin.last k) := by
        simp only [Function.comp_apply]
        have h1 : Fin.last k ≠ ⟨i, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        have h2 : Fin.last k ≠ ⟨i + 1, hi⟩ := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hinit : Fin.init (v ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) =
          (Fin.init v) ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hlt⟩ := by
        ext j
        simp only [Fin.init, Function.comp_apply]
        by_cases hj1 : j = ⟨i, by omega⟩
        · subst hj1
          have ha : (⟨i, by omega⟩ : Fin k).castSucc = ⟨i, by omega⟩ := rfl
          rw [ha, Equiv.swap_apply_left, Equiv.swap_apply_left]; rfl
        · by_cases hj2 : j = ⟨i + 1, hlt⟩
          · subst hj2
            have hb : (⟨i + 1, hlt⟩ : Fin k).castSucc = ⟨i + 1, hi⟩ := rfl
            rw [hb, Equiv.swap_apply_right, Equiv.swap_apply_right]; rfl
          · have h1 : j.castSucc ≠ ⟨i, by omega⟩ := fun h => hj1 (Fin.ext (by simpa using congrArg Fin.val h))
            have h2 : j.castSucc ≠ ⟨i + 1, hi⟩ := fun h => hj2 (Fin.ext (by simpa using congrArg Fin.val h))
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      rw [hlast, hinit, ih hfd i hlt]
    · -- Swap the last two indices: `i + 1 = k`
      have hik : i + 1 = k := by omega
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          -- `k + 1 = 2`, swap `0` and `1`
          have hi0 : i = 0 := by omega
          subst hi0
          have hsy : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
          have h1 := hsy.eq (v 0) (v 1)
          change (iteratedFDeriv ℝ 2 f x) (v ∘ Equiv.swap (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩) =
            (iteratedFDeriv ℝ 2 f x) v
          rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
          have hs0 : Equiv.swap (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ 0 = 1 := Equiv.swap_apply_left _ _
          have hs1 : Equiv.swap (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ 1 = 0 := Equiv.swap_apply_right _ _
          simp only [Function.comp_apply, hs0, hs1]
          exact h1.symm
        | succ m =>
          -- `k + 1 = m + 3`, `i = m + 1 ≥ 1`: peel index `0` via `iteratedFDeriv_succ_apply_left`
          have h0 : (v ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) 0 = v 0 := by
            simp only [Function.comp_apply]
            have h1 : (0 : Fin (m + 3)) ≠ ⟨i, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have h2 : (0 : Fin (m + 3)) ≠ ⟨i + 1, hi⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have htail : Fin.tail (v ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) =
              (Fin.tail v) ∘ Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
            ext j
            simp only [Fin.tail, Function.comp_apply]
            by_cases hj1 : j = ⟨m, by omega⟩
            · subst hj1
              have ha : (⟨m, by omega⟩ : Fin (m + 2)).succ = ⟨i, by omega⟩ := by ext; simp; omega
              rw [ha, Equiv.swap_apply_left, Equiv.swap_apply_left]
              congr 1; ext; simp; omega
            · by_cases hj2 : j = ⟨m + 1, by omega⟩
              · subst hj2
                have hb : (⟨m + 1, by omega⟩ : Fin (m + 2)).succ = ⟨i + 1, hi⟩ := by ext; simp; omega
                rw [hb, Equiv.swap_apply_right, Equiv.swap_apply_right]
                congr 1; ext; simp; omega
              · have h1 : j.succ ≠ ⟨i, by omega⟩ := fun h => hj1 (Fin.ext (by
                  have hv : j.1 + 1 = i := congrArg Fin.val h
                  change j.1 = m; omega))
                have h2 : j.succ ≠ ⟨i + 1, hi⟩ := fun h => hj2 (Fin.ext (by
                  have hv : j.1 + 1 = i + 1 := congrArg Fin.val h
                  change j.1 = m + 1; omega))
                rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
          rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, h0, htail]
          -- Evaluate `(fderiv (iteratedFDeriv (m+2) f) x (v 0)) w = fderiv (fun y => iteratedFDeriv (m+2) f y w) x (v 0)`
          have hcd_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ((m + 2 : ℕ) : ℕ∞ω) f y := by
            have h1 : ContDiffAt ℝ (((m + 3 : ℕ) : ℕ∞ω)) f x := hf
            have hne : (((m + 3 : ℕ) : ℕ∞ω)) ≠ (∞ : ℕ∞ω) := by
              intro h; exact ENat.natCast_ne_top (m + 3) (WithTop.coe_inj.mp h)
            exact (h1.eventually hne).mono fun y hy => hy.of_le (by exact_mod_cast (by omega : m + 2 ≤ m + 3))
          have heq_fn : (fun y => iteratedFDeriv ℝ (m + 2) f y
              ((Fin.tail v) ∘ Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩)) =ᶠ[𝓝 x]
              (fun y => iteratedFDeriv ℝ (m + 2) f y (Fin.tail v)) :=
            hcd_ev.mono fun y hy => ih hy m (by omega) (Fin.tail v)
          have hdiff_it : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 2) f) x := by
            have hcd1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ (m + 2) f) x :=
              hf.iteratedFDeriv_right (m := 1) (by exact_mod_cast (by omega : 1 + (m + 2) ≤ m + 1 + 1 + 1))
            exact hcd1.differentiableAt (by simp)
          have heval : ∀ w : Fin (m + 2) → X,
              (fderiv ℝ (iteratedFDeriv ℝ (m + 2) f) x (v 0)) w =
                fderiv ℝ (fun y => iteratedFDeriv ℝ (m + 2) f y w) x (v 0) := by
            intro w
            let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 2) => X) Z →L[ℝ] Z :=
              ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 2) => X) Z w
            have hcomp := ev.hasFDerivAt.comp x hdiff_it.hasFDerivAt
            exact (congrArg (fun L => L (v 0)) hcomp.fderiv).symm
          rw [heval, heval, heq_fn.fderiv_eq]

theorem iteratedFDeriv_perm {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : ℕ} {f : X → Y} {x : X} (hf : ContDiffAt ℝ k f x)
    (σ : Equiv.Perm (Fin k)) (v : Fin k → X) :
    iteratedFDeriv ℝ k f x (v ∘ σ) = iteratedFDeriv ℝ k f x v := by
  -- First prove for any transposition `Equiv.swap a b` with `a < b` by induction on `b - a`
  have hswap_lt : ∀ d : ℕ, ∀ (a b : Fin k), a.1 < b.1 → b.1 - a.1 = d →
      ∀ w : Fin k → X, iteratedFDeriv ℝ k f x (w ∘ Equiv.swap a b) = iteratedFDeriv ℝ k f x w := by
    intro d
    induction d with
    | zero => intro a b hlt hd; omega
    | succ d ih =>
      intro a b hlt hd w
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt2
      · have hb : b = ⟨a.1 + 1, by omega⟩ := Fin.ext heq.symm
        rw [hb]
        exact iteratedFDeriv_swap_adj k hf a.1 (by omega) w
      · let c : Fin k := ⟨b.1 - 1, by omega⟩
        have hac : a.1 < c.1 := by simp [c]; omega
        have hcb : c.1 + 1 = b.1 := by simp [c]; omega
        have hcomp : Equiv.swap a b = Equiv.swap c b * (Equiv.swap a c * Equiv.swap c b) := by
          ext j
          simp only [Equiv.Perm.mul_apply]
          by_cases hja : j = a
          · rw [hja]
            have h1 : a ≠ c := fun h => by have := congrArg Fin.val h; omega
            have h2 : a ≠ b := fun h => by have := congrArg Fin.val h; omega
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases hjb : j = b
            · rw [hjb]
              have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
              have hac_ne : a ≠ c := fun h => by have := congrArg Fin.val h; omega
              rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
                Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac_ne hab]
            · by_cases hjc : j = c
              · rw [hjc]
                have h1 : b ≠ a := fun h => by have := congrArg Fin.val h; omega
                have h2 : b ≠ c := fun h => by have := congrArg Fin.val h; omega
                rw [Equiv.swap_apply_of_ne_of_ne (hjc ▸ hja) (hjc ▸ hjb), Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_right]
              · rw [Equiv.swap_apply_of_ne_of_ne hja hjb, Equiv.swap_apply_of_ne_of_ne hjc hjb,
                  Equiv.swap_apply_of_ne_of_ne hja hjc, Equiv.swap_apply_of_ne_of_ne hjc hjb]
        have hbc_adj : ∀ u : Fin k → X,
            iteratedFDeriv ℝ k f x (u ∘ Equiv.swap c b) = iteratedFDeriv ℝ k f x u := by
          intro u
          have hb_eq : b = ⟨c.1 + 1, by omega⟩ := Fin.ext hcb.symm
          rw [hb_eq]
          exact iteratedFDeriv_swap_adj k hf c.1 (by omega) u
        rw [hcomp]
        change iteratedFDeriv ℝ k f x (((w ∘ Equiv.swap c b) ∘ Equiv.swap a c) ∘ Equiv.swap c b) = _
        rw [hbc_adj, ih a c hac (by simp [c]; omega), hbc_adj]
  have hswap : ∀ (a b : Fin k) (w : Fin k → X),
      iteratedFDeriv ℝ k f x (w ∘ Equiv.swap a b) = iteratedFDeriv ℝ k f x w := by
    intro a b w
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact hswap_lt (b.1 - a.1) a b hlt rfl w
    · have hab : a = b := Fin.ext heq
      subst hab; simp
    · rw [Equiv.swap_comm]
      exact hswap_lt (a.1 - b.1) b a hgt rfl w
  induction σ using Equiv.Perm.swap_induction_on generalizing v with
  | one => simp
  | swap_mul σ a b _ ih =>
    change iteratedFDeriv ℝ k f x ((v ∘ Equiv.swap a b) ∘ σ) = _
    rw [ih, hswap]

/-- Polarization identity for a symmetric continuous multilinear map over `ℝ`:
if `M` is permutation-invariant and vanishes on the diagonal `fun _ => w`, then `M = 0`. -/
theorem multilinear_eq_zero_of_symm_diag_zero {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y)
    (hsymm : ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → X), M (v ∘ σ) = M v)
    (hdiag : ∀ w : X, M (fun _ => w) = 0) :
    M = 0 := by
  classical
  ext v
  simp only [zero_apply]
  -- Evaluate `∑ S : Finset (Fin k), (-1)^(k - #S) • M (fun _ => ∑ i ∈ S, v i)` two ways!
  have hsum_zero : ∑ S : Finset (Fin k), ((-1 : ℝ) ^ (k - S.card)) • M (fun _ => ∑ i ∈ S, v i) = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    rw [hdiag, smul_zero]
  -- Expand each `M (fun _ => ∑ i ∈ S, v i)` by multilinearity
  have hexpand : ∀ S : Finset (Fin k),
      M (fun _ => ∑ i ∈ S, v i) =
        ∑ a ∈ (Fintype.piFinset fun _ : Fin k => S), M (fun j => v (a j)) := by
    intro S
    simpa using M.toMultilinearMap.map_sum_finset (fun _ i => v i) (fun _ : Fin k => S)
  have hswap_sum :
      ∑ S : Finset (Fin k), ((-1 : ℝ) ^ (k - S.card)) • M (fun _ => ∑ i ∈ S, v i) =
        ∑ a : Fin k → Fin k,
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => ∀ j : Fin k, a j ∈ S),
            (-1 : ℝ) ^ (k - S.card)) • M (fun j => v (a j)) := by
    trans (∑ S : Finset (Fin k), ∑ a : Fin k → Fin k,
      if (∀ j : Fin k, a j ∈ S) then ((-1 : ℝ) ^ (k - S.card)) • M (fun j => v (a j)) else 0)
    · apply Finset.sum_congr rfl; intro S _
      rw [hexpand S, Finset.smul_sum, ← Finset.sum_filter]
      apply Finset.sum_congr
      · ext a; simp [Fintype.mem_piFinset]
      · intros; rfl
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_smul, ← Finset.sum_filter]
  -- Coefficient of non-surjective `a` is `0`, and of bijective `a` is `1`
  have hcoeff : ∀ a : Fin k → Fin k,
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => ∀ j : Fin k, a j ∈ S),
        (-1 : ℝ) ^ (k - S.card)) = if Function.Surjective a then 1 else 0 := by
    intro a
    let R : Finset (Fin k) := Finset.univ.image a
    let C : Finset (Fin k) := Finset.univ \ R
    have hfilt : Finset.univ.filter (fun S : Finset (Fin k) => ∀ j : Fin k, a j ∈ S) =
        C.powerset.image (fun T => R ∪ T) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powerset]
      constructor
      · intro hS
        refine ⟨S \ R, ?_, ?_⟩
        · intro x hx
          simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
          exact hx.2
        · ext x
          simp only [Finset.mem_union, Finset.mem_sdiff]
          by_cases hxR : x ∈ R
          · rcases Finset.mem_image.mp hxR with ⟨j, _, rfl⟩
            exact ⟨fun _ => hS j, fun _ => Or.inl hxR⟩
          · exact ⟨fun h => Or.elim h (fun h1 => (hxR h1).elim) And.left, fun h => Or.inr ⟨h, hxR⟩⟩
      · rintro ⟨T, _, rfl⟩ j
        exact Finset.mem_union_left T (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    have hinj : Set.InjOn (fun T : Finset (Fin k) => R ∪ T) (C.powerset : Set (Finset (Fin k))) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have hd1 : Disjoint R T₁ := Finset.disjoint_left.mpr fun x hxR hxT =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₁ hxT)).2 hxR
      have hd2 : Disjoint R T₂ := Finset.disjoint_left.mpr fun x hxR hxT =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₂ hxT)).2 hxR
      ext x
      have hx_iff := Finset.ext_iff.mp heq x
      simp only [Finset.mem_union] at hx_iff
      constructor
      · intro h1
        have hnotR : x ∉ R := Finset.disjoint_right.mp hd1 h1
        exact (hx_iff.mp (Or.inr h1)).resolve_left hnotR
      · intro h2
        have hnotR : x ∉ R := Finset.disjoint_right.mp hd2 h2
        exact (hx_iff.mpr (Or.inr h2)).resolve_left hnotR
    rw [hfilt, Finset.sum_image hinj]
    have hcard_eq : ∀ T ∈ C.powerset, k - (R ∪ T).card = C.card - T.card := by
      intro T hT
      have hTC : T ⊆ C := Finset.mem_powerset.mp hT
      have hdisj : Disjoint R T := Finset.disjoint_left.mpr fun x hxR hxT =>
        (Finset.mem_sdiff.mp (hTC hxT)).2 hxR
      have hRC : R.card + C.card = k := by
        have hdisjRC : Disjoint R C := Finset.disjoint_sdiff
        have hun : R ∪ C = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ R)
        rw [← Finset.card_union_of_disjoint hdisjRC, hun, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hdisj]
      have hle : T.card ≤ C.card := Finset.card_le_card hTC
      omega
    have hsum_pow : ∑ T ∈ C.powerset, (-1 : ℝ) ^ (k - (R ∪ T).card) =
        ∑ T ∈ C.powerset, (-1 : ℝ) ^ (C.card - T.card) :=
      Finset.sum_congr rfl fun T hT => by rw [hcard_eq T hT]
    rw [hsum_pow]
    by_cases hsurj : Function.Surjective a
    · simp only [hsurj, ↓reduceIte]
      have hC0 : C = ∅ := by
        ext x
        simp only [C, R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.notMem_empty, iff_false, not_not]
        rcases hsurj x with ⟨j, rfl⟩
        exact ⟨j, rfl⟩
      simp [hC0]
    · simp only [hsurj, ↓reduceIte]
      have hC_ne : C.Nonempty := by
        rw [Function.Surjective] at hsurj
        push Not at hsurj
        rcases hsurj with ⟨y, hy⟩
        refine ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, ?_⟩⟩
        simp only [R, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact hy
      -- `∑ T ⊆ C, (-1)^(C.card - T.card) = (1 + (-1))^(C.card) = 0` via `Finset.sum_powerset_neg_one`
      -- Prove directly by pairing `T` with `T ∪ {x₀}` for `x₀ ∈ C`!
      rcases hC_ne with ⟨x₀, hx₀⟩
      let C' : Finset (Fin k) := C.erase x₀
      have hC_eq : C = insert x₀ C' := (Finset.insert_erase hx₀).symm
      have hx₀_not : x₀ ∉ C' := Finset.notMem_erase x₀ C
      have hcardC : C.card = C'.card + 1 := by
        rw [hC_eq, Finset.card_insert_of_notMem hx₀_not]
      rw [hC_eq, Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib]
          apply Finset.sum_eq_zero
          intro T hT
          have hTC' : T ⊆ C' := Finset.mem_powerset.mp hT
          have hx₀T : x₀ ∉ T := fun h => hx₀_not (hTC' h)
          have hle : T.card ≤ C'.card := Finset.card_le_card hTC'
          rw [Finset.card_insert_of_notMem hx₀T, Finset.card_insert_of_notMem hx₀_not]
          have hsub : C'.card + 1 - T.card = (C'.card - T.card) + 1 := by omega
          have hsub2 : C'.card + 1 - (T.card + 1) = C'.card - T.card := by omega
          rw [hsub, hsub2, pow_succ]
          ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have hx1 : x₀ ∉ T₁ := fun h => hx₀_not (Finset.mem_powerset.mp hT₁ h)
          have hx2 : x₀ ∉ T₂ := fun h => hx₀_not (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun S => S.erase x₀) heq
          simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
      · rw [Finset.disjoint_left]
        intro T hT hT2
        rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
        exact hx₀_not (Finset.mem_powerset.mp hT (Finset.mem_insert_self x₀ S))
  rw [hswap_sum] at hsum_zero
  have hfact : ∑ a : Fin k → Fin k,
      (if Function.Surjective a then (1 : ℝ) else 0) • M (fun j => v (a j)) =
      (k.factorial : ℝ) • M v := by
    have h1 : ∀ a : Fin k → Fin k,
        (if Function.Surjective a then (1 : ℝ) else 0) • M (fun j => v (a j)) =
        if Function.Surjective a then M v else 0 := by
      intro a
      by_cases hs : Function.Surjective a
      · simp only [hs, ↓reduceIte, one_smul]
        have hbij : Function.Bijective a := (Finite.injective_iff_surjective.mpr hs) |> fun hi => ⟨hi, hs⟩
        exact hsymm (Equiv.ofBijective a hbij) v
      · simp only [hs, ↓reduceIte, zero_smul]
    simp_rw [h1, ← Finset.sum_filter, Finset.sum_const]
    -- Number of surjective `Fin k → Fin k` equals `k!` (bijection with `Equiv.Perm (Fin k)`)
    have hcard : (Finset.univ.filter (fun a : Fin k → Fin k => Function.Surjective a)).card = k.factorial := by
      have heq : (Finset.univ.filter (fun a : Fin k → Fin k => Function.Surjective a)).card =
          Fintype.card (Equiv.Perm (Fin k)) := by
        symm
        apply Finset.card_bij (fun (σ : Equiv.Perm (Fin k)) _ => (σ : Fin k → Fin k))
        · intro σ _; simp [σ.surjective]
        · intro σ₁ _ σ₂ _ h; exact Equiv.coe_fn_injective h
        · intro a ha
          have hs : Function.Surjective a := (Finset.mem_filter.mp ha).2
          have hbij : Function.Bijective a := ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
          exact ⟨Equiv.ofBijective a hbij, Finset.mem_univ _, rfl⟩
      rw [heq, Fintype.card_perm, Fintype.card_fin]
    rw [hcard, Nat.cast_smul_eq_nsmul]
  simp_rw [hcoeff] at hsum_zero
  rw [hfact] at hsum_zero
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact (smul_eq_zero.mp hsum_zero).resolve_left hne

theorem iteratedFDeriv_eq_zero_of_diag_zero {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : ℕ} {f : X → Y} {x : X} (hf : ContDiffAt ℝ k f x)
    (hdiag : ∀ w : X, iteratedFDeriv ℝ k f x (fun _ => w) = 0) :
    iteratedFDeriv ℝ k f x = 0 :=
  multilinear_eq_zero_of_symm_diag_zero _ (iteratedFDeriv_perm hf) hdiag

/-! ## 2. Directional iterated derivatives and 1D Taylor jet matching -/

theorem iteratedFDeriv_diag_eq_iteratedDeriv {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ∀ (k : ℕ) {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {f : X → Z} {x : X}, ContDiffAt ℝ k f x →
      ∀ w : X, iteratedFDeriv ℝ k f x (fun _ => w) =
        iteratedDeriv k (fun t : ℝ => f (x + t • w)) 0 := by
  intro k
  induction k with
  | zero =>
    intro Z _ _ f x _ w
    simp [iteratedDeriv_zero]
  | succ k ih =>
    intro Z _ _ f x hf w
    rw [iteratedFDeriv_succ_apply_right, iteratedDeriv_succ']
    have hfd_cd : ContDiffAt ℝ k (fderiv ℝ f) x :=
      hf.fderiv_right (m := (k : ℕ∞ω)) (by norm_cast)
    have hline_cont : ContinuousAt (fun t : ℝ => x + t • w) 0 := by fun_prop
    have hdiff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
      have h1 : ContDiffAt ℝ 1 f x := hf.of_le (by exact_mod_cast Nat.succ_pos k)
      exact (h1.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
    have hderiv_ev : deriv (fun t : ℝ => f (x + t • w)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => fderiv ℝ f (x + t • w) w := by
      filter_upwards [hline_cont.eventually (by simpa using hdiff_ev)] with t ht
      have hlin : HasDerivAt (fun s : ℝ => x + s • w) w t := by
        have := ((hasDerivAt_id t).smul_const w).const_add x
        simpa using this
      exact (ht.hasFDerivAt.comp_hasDerivAt t hlin).deriv
    have heq1 : iteratedDeriv k (deriv (fun t : ℝ => f (x + t • w))) (0 : ℝ) =
        iteratedDeriv k (fun t : ℝ => fderiv ℝ f (x + t • w) w) (0 : ℝ) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
        eventuallyEq_iteratedFDeriv_eq k hderiv_ev]
    rw [heq1]
    let ev : (X →L[ℝ] Z) →L[ℝ] Z := ContinuousLinearMap.apply ℝ Z w
    have hcomp_cd : ContDiffAt ℝ k (fun t : ℝ => fderiv ℝ f (x + t • w)) (0 : ℝ) := by
      have hlin : ContDiff ℝ (∞ : ℕ∞ω) (fun t : ℝ => x + t • w) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hfd0 : ContDiffAt ℝ k (fderiv ℝ f) (x + (0 : ℝ) • w) := by simpa using hfd_cd
      exact hfd0.comp (0 : ℝ) (hlin.contDiffAt.of_le (by simp))
    have hev_it : iteratedDeriv k (fun t : ℝ => ev (fderiv ℝ f (x + t • w))) (0 : ℝ) =
        ev (iteratedDeriv k (fun t : ℝ => fderiv ℝ f (x + t • w)) (0 : ℝ)) := by
      have h1 := ev.iteratedFDeriv_comp_left hcomp_cd le_rfl
      have h2 := congrFun (congrArg DFunLike.coe h1) (fun _ => (1 : ℝ))
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
      exact h2
    change (iteratedFDeriv ℝ k (fderiv ℝ f) x (fun _ => w)) w =
      iteratedDeriv k (fun t : ℝ => ev (fderiv ℝ f (x + t • w))) (0 : ℝ)
    rw [hev_it, ih hfd_cd w]
    rfl

/-- Local 1D Taylor expansion `g(t) - ∑_{j ≤ k} (t^j / j!) • g^{(j)}(0) = o(t^k)` at `0`. -/
theorem taylor_isLittleO_at_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : ℕ} {g : ℝ → Y} (hg : ContDiffAt ℝ k g 0) :
    (fun t : ℝ => g t - ∑ j ∈ Finset.range (k + 1),
      ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j g 0) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ k) := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ k g t := hg.eventually (by simp)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hball⟩
  let s : Set ℝ := Metric.ball 0 ε
  have hcdOn : ContDiffOn ℝ k g s := fun t ht => (hball ht).contDiffWithinAt
  have h0s : (0 : ℝ) ∈ s := Metric.mem_ball_self hε
  have hnhds : 𝓝[s] (0 : ℝ) = 𝓝 (0 : ℝ) := nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds h0s)
  have hlo := taylor_isLittleO (convex_ball (0 : ℝ) ε) h0s hcdOn
  rw [hnhds] at hlo
  have htay : ∀ t : ℝ, taylorWithinEval g k s 0 t =
      ∑ j ∈ Finset.range (k + 1), ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j g 0 := by
    intro t
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro j _
    have hs_nhds : s ∈ 𝓝 (0 : ℝ) := Metric.isOpen_ball.mem_nhds h0s
    have hit_eq : iteratedDerivWithin j g s 0 = iteratedDeriv j g 0 := by
      have h1 : iteratedDerivWithin j g s =ᶠ[𝓝 (0 : ℝ)] iteratedDeriv j g := by
        filter_upwards [hs_nhds] with y hy
        exact iteratedDerivWithin_of_isOpen Metric.isOpen_ball hy
      exact h1.eq_of_nhds
    rw [hit_eq, sub_zero]
  have hlo' : (fun t : ℝ => g t - taylorWithinEval g k s 0 t) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ k) := by
    simpa only [sub_zero] using hlo
  simpa only [htay] using hlo'

private lemma const_smul_pow_eq_zero_of_isLittleO {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {j : ℕ} {c : Y}
    (h : (fun t : ℝ => t ^ j • c) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ j)) :
    c = 0 := by
  by_contra hc
  have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hbound := h.bound (by positivity : 0 < ‖c‖ / 2)
  rw [Metric.eventually_nhds_iff] at hbound
  rcases hbound with ⟨ε, hε, hball⟩
  let t : ℝ := ε / 2
  have ht_pos : 0 < t := by positivity
  have hdist : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp [t]; linarith
  have h1 := hball hdist
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ht_pos j)] at h1
  have hpow_pos : 0 < t ^ j := pow_pos ht_pos j
  nlinarith

theorem iteratedDeriv_eq_zero_of_isLittleO {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : ℕ} {g : ℝ → Y} (hg : ContDiffAt ℝ k g 0)
    (hlo : g =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ k)) :
    ∀ j ≤ k, iteratedDeriv j g 0 = 0 := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hjk
    have hg_j : ContDiffAt ℝ j g 0 := hg.of_le (by exact_mod_cast hjk)
    have htay := taylor_isLittleO_at_zero hg_j
    have hsum : ∀ t : ℝ, ∑ i ∈ Finset.range (j + 1),
        ((i.factorial : ℝ)⁻¹ * t ^ i) • iteratedDeriv i g 0 =
        t ^ j • ((j.factorial : ℝ)⁻¹ • iteratedDeriv j g 0) := by
      intro t
      rw [Finset.sum_range_succ]
      have h0 : ∑ i ∈ Finset.range j,
          ((i.factorial : ℝ)⁻¹ * t ^ i) • iteratedDeriv i g 0 = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hij : i < j := Finset.mem_range.mp hi
        rw [ih i hij (by omega), smul_zero]
      rw [h0, zero_add, mul_comm, smul_smul]
    have htay' : (fun t : ℝ => g t - t ^ j • ((j.factorial : ℝ)⁻¹ • iteratedDeriv j g 0)) =o[𝓝 (0 : ℝ)]
        (fun t : ℝ => t ^ j) := by
      simpa only [hsum] using htay
    have hpow_bigO : (fun t : ℝ => t ^ k) =O[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ j) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| ≤ 1 := by
        have hcont : ContinuousAt (fun t : ℝ => |t|) 0 := continuous_abs.continuousAt
        exact hcont.eventually (Iic_mem_nhds (by norm_num))
      filter_upwards [hev] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul]
      exact pow_le_pow_of_le_one (abs_nonneg t) ht hjk
    have hg_loj : g =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ j) := hlo.trans_isBigO hpow_bigO
    have hterm : (fun t : ℝ => t ^ j • ((j.factorial : ℝ)⁻¹ • iteratedDeriv j g 0)) =o[𝓝 (0 : ℝ)]
        (fun t : ℝ => t ^ j) := by
      have hsub := hg_loj.sub htay'
      simpa using hsub
    have hzero := const_smul_pow_eq_zero_of_isLittleO hterm
    have hfac_ne : ((j.factorial : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    exact (smul_eq_zero.mp hzero).resolve_left hfac_ne

theorem isLittleO_of_iteratedDeriv_eq_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : ℕ} {g : ℝ → Y} (hg : ContDiffAt ℝ k g 0)
    (hzero : ∀ j ≤ k, iteratedDeriv j g 0 = 0) :
    g =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ k) := by
  have htay := taylor_isLittleO_at_zero hg
  have hsum : ∀ t : ℝ, ∑ j ∈ Finset.range (k + 1),
      ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j g 0 = 0 := fun t =>
    Finset.sum_eq_zero fun j hj => by rw [hzero j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), smul_zero]
  simpa only [hsum, sub_zero] using htay

theorem iteratedDeriv_eq_of_sub_isLittleO {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : ℕ} {g : ℝ → Y} {c : Y} (hg : ContDiffAt ℝ k g 0)
    (hlo : (fun t : ℝ => g t - t ^ k • c) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ k)) :
    iteratedDeriv k g 0 = (k.factorial : ℝ) • c := by
  let p : ℝ → Y := fun t => t ^ k • c
  have hp_cd : ContDiff ℝ (∞ : ℕ∞ω) p := (contDiff_id.pow k).smul contDiff_const
  have hsub_cd : ContDiffAt ℝ k (fun t => g t - p t) 0 := hg.sub (hp_cd.contDiffAt.of_le (by simp))
  have h0 := iteratedDeriv_eq_zero_of_isLittleO hsub_cd hlo k le_rfl
  have hsub_eq : iteratedDeriv k (fun t => g t - p t) 0 = iteratedDeriv k g 0 - iteratedDeriv k p 0 := by
    have h1 := iteratedFDeriv_sub_apply hg (hp_cd.contDiffAt.of_le (by simp))
    have h2 := congrFun (congrArg DFunLike.coe h1) (fun _ => (1 : ℝ))
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
    exact h2
  have hp_it : iteratedDeriv k p 0 = (k.factorial : ℝ) • c := by
    have hcomp : p = (fun t : ℝ => t ^ k) • (fun _ : ℝ => c) := rfl
    -- Compute `iteratedDeriv k (fun t => t ^ k • c) 0` directly via `LinearMap.toContinuousLinearMap`
    let L : ℝ →L[ℝ] Y := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) c
    have hpL : p = L ∘ (fun t : ℝ => t ^ k) := funext fun t => by simp [p, L]
    have hcd_pow : ContDiffAt ℝ k (fun t : ℝ => t ^ k) 0 := contDiffAt_id.pow k
    have hL := L.iteratedFDeriv_comp_left hcd_pow le_rfl
    have hL1 := congrFun (congrArg DFunLike.coe hL) (fun _ => (1 : ℝ))
    have hpow_it : iteratedDeriv k (fun t : ℝ => t ^ k) (0 : ℝ) = (k.factorial : ℝ) := by
      have hpow_all : ∀ n : ℕ, iteratedDeriv n (fun t : ℝ => t ^ n) (0 : ℝ) = (n.factorial : ℝ) := by
        intro n
        induction n with
        | zero => simp [iteratedDeriv_zero]
        | succ n ihn =>
          rw [iteratedDeriv_succ']
          have hderiv : deriv (fun t : ℝ => t ^ (n + 1)) = fun t : ℝ => ((n + 1 : ℕ) : ℝ) * t ^ n := by
            funext t
            simp [Nat.cast_add, Nat.cast_one]
          have hit_cmul : ∀ (k : ℕ) (c : ℝ) (h : ℝ → ℝ) (y : ℝ),
              iteratedDeriv k (fun t => c * h t) y = c * iteratedDeriv k h y := by
            intro k c h
            induction k generalizing h with
            | zero => intro y; simp [iteratedDeriv_zero]
            | succ k ihk =>
              intro y
              rw [iteratedDeriv_succ', iteratedDeriv_succ']
              have hd : deriv (fun t => c * h t) = fun t => c * deriv h t :=
                funext fun t => deriv_const_mul_field c
              rw [hd, ihk]
          rw [hderiv, hit_cmul, ihn, Nat.factorial_succ, Nat.cast_mul]
      exact hpow_all k
    rw [hpL]
    change (iteratedFDeriv ℝ k (L ∘ fun t : ℝ => t ^ k) 0) (fun _ => 1) = _
    rw [hL1]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, L,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    have : (iteratedFDeriv ℝ k (fun t : ℝ => t ^ k) 0) (fun _ => 1) = iteratedDeriv k (fun t : ℝ => t ^ k) 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
    rw [this, hpow_it]
  rw [hsub_eq, hp_it, sub_eq_zero] at h0
  exact h0

theorem isLittleO_of_isBigO_pow_succ {Y : Type*} [NormedAddCommGroup Y]
    {k : ℕ} {g : ℝ → Y} (hbig : g =O[𝓝 (0 : ℝ)] (fun t : ℝ => |t| ^ (k + 1))) :
    g =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ k) := by
  have h1 : (fun t : ℝ => |t| ^ (k + 1)) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ k) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| ≤ c :=
      continuous_abs.continuousAt.eventually (Iic_mem_nhds (by simpa using hc))
    filter_upwards [hev] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_abs, abs_pow, pow_succ]
    have hnn : 0 ≤ |t| ^ k := pow_nonneg (abs_nonneg t) k
    nlinarith
  exact hbig.trans_isLittleO h1

/-! ## 3. Multivariate Big-O / Little-o jet matching -/

theorem vanishesThrough_of_line_isLittleO {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : ℕ} {f : X → Y} {x : X} (hf : ContDiffAt ℝ k f x)
    (hline : ∀ w : X, (fun t : ℝ => f (x + t • w)) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ k)) :
    f x = 0 ∧ VanishesThrough k f x := by
  have hall : ∀ j ≤ k, iteratedFDeriv ℝ j f x = 0 := by
    intro j hjk
    have hfj : ContDiffAt ℝ j f x := hf.of_le (by exact_mod_cast hjk)
    apply iteratedFDeriv_eq_zero_of_diag_zero hfj
    intro w
    rw [iteratedFDeriv_diag_eq_iteratedDeriv j hfj w]
    have hlin : ContDiff ℝ (∞ : ℕ∞ω) (fun t : ℝ => x + t • w) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hhf : ContDiffAt ℝ k f (x + (0 : ℝ) • w) := by simpa using hf
    have hgj : ContDiffAt ℝ k (fun t : ℝ => f (x + t • w)) 0 :=
      hhf.comp 0 (hlin.contDiffAt.of_le (by simp))
    exact iteratedDeriv_eq_zero_of_isLittleO hgj (hline w) j hjk
  refine ⟨?_, fun j _ hjk => hall j hjk⟩
  have h0 := congrFun (congrArg DFunLike.coe (hall 0 (Nat.zero_le k))) Fin.elim0
  simpa using h0

theorem vanishesThrough_of_isBigO {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : ℕ} {f : X → Y} {x : X} (hf : ContDiffAt ℝ k f x)
    (hbig : f =O[𝓝 x] (fun y : X => ‖y - x‖ ^ (k + 1))) :
    f x = 0 ∧ VanishesThrough k f x := by
  apply vanishesThrough_of_line_isLittleO hf
  intro w
  apply isLittleO_of_isBigO_pow_succ
  rw [Asymptotics.isBigO_iff] at hbig ⊢
  rcases hbig with ⟨C, hC⟩
  have htend : Tendsto (fun t : ℝ => x + t • w) (𝓝 (0 : ℝ)) (𝓝 x) := by
    have h1 : ContinuousAt (fun t : ℝ => x + t • w) 0 := by fun_prop
    simpa using h1.tendsto
  refine ⟨C * ‖w‖ ^ (k + 1), ?_⟩
  filter_upwards [htend.eventually hC] with t ht
  have hsub : (x + t • w) - x = t • w := by abel
  rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow] at ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at ht ⊢
  calc ‖f (x + t • w)‖ ≤ C * (|t| ^ (k + 1) * ‖w‖ ^ (k + 1)) := ht
    _ = C * ‖w‖ ^ (k + 1) * |t| ^ (k + 1) := by ring

theorem iteratedFDeriv_eq_of_sub_isBigO {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : ℕ} {f p : X → Y} {x : X} (hf : ContDiffAt ℝ k f x) (hp : ContDiffAt ℝ k p x)
    (hbig : (fun y => f y - p y) =O[𝓝 x] (fun y : X => ‖y - x‖ ^ (k + 1))) :
    ∀ j ≤ k, iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j p x := by
  have ⟨h0, hvan⟩ := vanishesThrough_of_isBigO (hf.sub hp) hbig
  intro j hjk
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · ext v
    have hfx : f x = p x := sub_eq_zero.mp h0
    simp [hfx]
  · have hsub := iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast hjk))
      (hp.of_le (by exact_mod_cast hjk))
    have hv := hvan j hjpos hjk
    change iteratedFDeriv ℝ j (f - p) x = 0 at hv
    rw [hsub, sub_eq_zero] at hv
    exact hv

theorem iteratedFDeriv_ne_zero_of_line_poly {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : ℕ} {f : X → Y} {x w : X} {c : Y} (hf : ContDiffAt ℝ k f x) (hc : c ≠ 0)
    (hlo : (fun t : ℝ => f (x + t • w) - t ^ k • c) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ k)) :
    iteratedFDeriv ℝ k f x ≠ 0 := by
  intro hzero
  have hdiag : iteratedFDeriv ℝ k f x (fun _ => w) = 0 := by rw [hzero]; simp
  rw [iteratedFDeriv_diag_eq_iteratedDeriv k hf w] at hdiag
  have hlin : ContDiff ℝ (∞ : ℕ∞ω) (fun t : ℝ => x + t • w) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hhf : ContDiffAt ℝ k f (x + (0 : ℝ) • w) := by simpa using hf
  have hg : ContDiffAt ℝ k (fun t : ℝ => f (x + t • w)) 0 :=
    hhf.comp 0 (hlin.contDiffAt.of_le (by simp))
  have heq := iteratedDeriv_eq_of_sub_isLittleO hg hlo
  rw [hdiag] at heq
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact hc ((smul_eq_zero.mp heq.symm).resolve_left hfac_ne)

/-! ## 4. First-order curve agreement `Agree1` (value and derivative at `0`) -/

/-- Two curves `f, g : ℝ → X` agree through first order at `0`. -/
def Agree1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f g : ℝ → X) : Prop :=
  f 0 = g 0 ∧ deriv f 0 = deriv g 0

namespace Agree1

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma refl (f : ℝ → X) : Agree1 f f := ⟨rfl, rfl⟩

lemma symm {f g : ℝ → X} (h : Agree1 f g) : Agree1 g f := ⟨h.1.symm, h.2.symm⟩

lemma trans {f g h : ℝ → X} (h1 : Agree1 f g) (h2 : Agree1 g h) : Agree1 f h :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

lemma of_eventuallyEq {f g : ℝ → X} (h : f =ᶠ[𝓝 (0 : ℝ)] g) : Agree1 f g :=
  ⟨h.eq_of_nhds, h.deriv_eq⟩

lemma add {f₁ g₁ f₂ g₂ : ℝ → X}
    (hf₁ : DifferentiableAt ℝ f₁ 0) (hg₁ : DifferentiableAt ℝ g₁ 0)
    (hf₂ : DifferentiableAt ℝ f₂ 0) (hg₂ : DifferentiableAt ℝ g₂ 0)
    (h1 : Agree1 f₁ g₁) (h2 : Agree1 f₂ g₂) :
    Agree1 (fun s => f₁ s + f₂ s) (fun s => g₁ s + g₂ s) := by
  refine ⟨by dsimp only; rw [h1.1, h2.1], ?_⟩
  rw [deriv_fun_add hf₁ hf₂, deriv_fun_add hg₁ hg₂, h1.2, h2.2]

lemma sub {f₁ g₁ f₂ g₂ : ℝ → X}
    (hf₁ : DifferentiableAt ℝ f₁ 0) (hg₁ : DifferentiableAt ℝ g₁ 0)
    (hf₂ : DifferentiableAt ℝ f₂ 0) (hg₂ : DifferentiableAt ℝ g₂ 0)
    (h1 : Agree1 f₁ g₁) (h2 : Agree1 f₂ g₂) :
    Agree1 (fun s => f₁ s - f₂ s) (fun s => g₁ s - g₂ s) := by
  refine ⟨by dsimp only; rw [h1.1, h2.1], ?_⟩
  rw [deriv_fun_sub hf₁ hf₂, deriv_fun_sub hg₁ hg₂, h1.2, h2.2]

lemma mul {f₁ g₁ f₂ g₂ : ℝ → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ 0) (hg₁ : DifferentiableAt ℝ g₁ 0)
    (hf₂ : DifferentiableAt ℝ f₂ 0) (hg₂ : DifferentiableAt ℝ g₂ 0)
    (h1 : Agree1 f₁ g₁) (h2 : Agree1 f₂ g₂) :
    Agree1 (fun s => f₁ s * f₂ s) (fun s => g₁ s * g₂ s) := by
  refine ⟨by dsimp only; rw [h1.1, h2.1], ?_⟩
  rw [deriv_fun_mul hf₁ hf₂, deriv_fun_mul hg₁ hg₂, h1.1, h1.2, h2.1, h2.2]

lemma smul {c₁ c₂ : ℝ → ℝ} {f₁ f₂ : ℝ → X}
    (hc₁ : DifferentiableAt ℝ c₁ 0) (hc₂ : DifferentiableAt ℝ c₂ 0)
    (hf₁ : DifferentiableAt ℝ f₁ 0) (hf₂ : DifferentiableAt ℝ f₂ 0)
    (hc : Agree1 c₁ c₂) (hf : Agree1 f₁ f₂) :
    Agree1 (fun s => c₁ s • f₁ s) (fun s => c₂ s • f₂ s) := by
  refine ⟨by dsimp only; rw [hc.1, hf.1], ?_⟩
  have h1 := (hc₁.hasDerivAt.smul hf₁.hasDerivAt).deriv
  have h2 := (hc₂.hasDerivAt.smul hf₂.hasDerivAt).deriv
  change deriv (c₁ • f₁) 0 = deriv (c₂ • f₂) 0
  rw [h1, h2, hc.1, hc.2, hf.1, hf.2]

lemma inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f₁ g₁ f₂ g₂ : ℝ → E}
    (hf₁ : DifferentiableAt ℝ f₁ 0) (hg₁ : DifferentiableAt ℝ g₁ 0)
    (hf₂ : DifferentiableAt ℝ f₂ 0) (hg₂ : DifferentiableAt ℝ g₂ 0)
    (h1 : Agree1 f₁ g₁) (h2 : Agree1 f₂ g₂) :
    Agree1 (fun s => ⟪f₁ s, f₂ s⟫) (fun s => ⟪g₁ s, g₂ s⟫) := by
  refine ⟨by dsimp only; rw [h1.1, h2.1], ?_⟩
  have hd1 := (hf₁.hasDerivAt.inner ℝ hf₂.hasDerivAt).deriv
  have hd2 := (hg₁.hasDerivAt.inner ℝ hg₂.hasDerivAt).deriv
  rw [hd1, hd2, h1.1, h1.2, h2.1, h2.2]

lemma comp {F : X → Y} {f g : ℝ → X}
    (hF : DifferentiableAt ℝ F (f 0))
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (h : Agree1 f g) :
    Agree1 (F ∘ f) (F ∘ g) := by
  refine ⟨by simp [h.1], ?_⟩
  have hd1 := (hF.hasFDerivAt.comp_hasDerivAt 0 hf.hasDerivAt).deriv
  have hd2 := ((h.1 ▸ hF).hasFDerivAt.comp_hasDerivAt 0 hg.hasDerivAt).deriv
  rw [hd1, hd2, h.1, h.2]

lemma const_of_localMax {f : ℝ → ℝ} {c : ℝ} (hf0 : f 0 = c)
    (hmax : ∀ᶠ s in 𝓝 (0 : ℝ), f s ≤ c) :
    Agree1 f (fun _ => c) := by
  refine ⟨hf0, ?_⟩
  have hlm : IsLocalMax f 0 := by
    filter_upwards [hmax] with s hs
    rwa [hf0]
  rw [hlm.deriv_eq_zero, deriv_const]

end Agree1

end Ivrii.AppendixA
