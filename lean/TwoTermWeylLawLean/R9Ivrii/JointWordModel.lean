module
public import TwoTermWeylLawLean.R9Ivrii.SymSplitPairDescent
public import TwoTermWeylLawLean.R9Ivrii.FreeOver
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! ## Reduced-word path model and simultaneous induction assertions (§§12.1–12.4, §13.4, §18.1)

Defines:
- `MirrorKind.algDeg`, `Letter.rev`, `wordRev`, and their combinatorial invariance lemmas;
- `ReducedWordModel S M`: the concrete reduced-path interface (`Path W` with associative slicing,
  reversal, and local subword swapping) plus geometric axioms G1–G4;
- Clean derived path combinators (`headPath`, `tailPath`, `initPath`, `lastPath`, `swapWhole`,
  `swapTail`, `swapInit`) hiding all list-cast bookkeeping;
- The five simultaneous induction assertions (`NonalgFreeAt`, `AlgSplitAt`, `OppEndsAt`,
  `MarkedKernelAt`, `LineKernelAt`, bundled as `IndAll`). -/

@[expose] public section
noncomputable section

open Equiv

namespace Ivrii.Formal

section WordRevHelpers

variable {Label : Type} (S : WordSystem Label)

/-- Algebraic degree of a mirror kind (`2` for quadric, `e` for nonquadric, `0` for nonalgebraic). -/
def MirrorKind.algDeg : MirrorKind → ℕ
  | .quadric => 2
  | .nonquadric e _ => e
  | .nonalgebraic => 0

theorem MirrorKind.two_le_algDeg {k : MirrorKind} (hk : k ≠ .nonalgebraic) : 2 ≤ k.algDeg := by
  cases k with
  | quadric => decide
  | nonquadric e he => exact le_trans (by decide) he
  | nonalgebraic => exact absurd rfl hk

/-- Reversing a single letter (negating the exponent for a quadric power). -/
def Letter.rev (a : Letter Label) : Letter Label :=
  ⟨a.label, if S.kind a.label = .quadric then -a.power else a.power⟩

@[simp] theorem Letter.rev_label (a : Letter Label) : (Letter.rev S a).label = a.label := rfl

@[simp] theorem Letter.rev_rev (a : Letter Label) : Letter.rev S (Letter.rev S a) = a := by
  cases a with | mk lbl p =>
  simp only [Letter.rev]
  split_ifs <;> simp

/-- Reversing a word (reversing order and reversing each letter). -/
def wordRev (W : List (Letter Label)) : List (Letter Label) :=
  (W.map (Letter.rev S)).reverse

@[simp] theorem wordRev_nil : wordRev S [] = [] := rfl

@[simp] theorem wordRev_singleton (a : Letter Label) : wordRev S [a] = [Letter.rev S a] := rfl

@[simp] theorem wordRev_length (W : List (Letter Label)) : (wordRev S W).length = W.length := by
  simp [wordRev]

@[simp] theorem wordRev_append (W₁ W₂ : List (Letter Label)) :
    wordRev S (W₁ ++ W₂) = wordRev S W₂ ++ wordRev S W₁ := by
  simp [wordRev]

@[simp] theorem wordRev_rev (W : List (Letter Label)) : wordRev S (wordRev S W) = W := by
  simp [wordRev, List.map_reverse, List.map_map, Function.comp_def]

theorem adjSwap_map_rev {W₁ W₂ : List (Letter Label)} (h : AdjSwap S W₁ W₂) :
    AdjSwap S (W₁.map (Letter.rev S)) (W₂.map (Letter.rev S)) := by
  cases h with
  | swap pre post x y hxy =>
    simpa [List.map_append] using
      AdjSwap.swap (pre.map (Letter.rev S)) (post.map (Letter.rev S))
        (Letter.rev S x) (Letter.rev S y) hxy

theorem swapEquiv_map_rev {W₁ W₂ : List (Letter Label)} (h : SwapEquiv S W₁ W₂) :
    SwapEquiv S (W₁.map (Letter.rev S)) (W₂.map (Letter.rev S)) := by
  induction h with
  | refl => exact swapEquiv_refl S _
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (adjSwap_map_rev S hstep)

theorem swapEquiv_wordRev {W₁ W₂ : List (Letter Label)} (h : SwapEquiv S W₁ W₂) :
    SwapEquiv S (wordRev S W₁) (wordRev S W₂) :=
  swapEquiv_reverse S (swapEquiv_map_rev S h)

theorem reduced_map_rev {W : List (Letter Label)} (h : Reduced S W) :
    Reduced S (W.map (Letter.rev S)) := by
  constructor
  · intro x hx hq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    change S.kind y.label = .quadric at hq
    have hpy : y.power ≠ 0 := h.1 y hy hq
    simp only [Letter.rev, hq, ↓reduceIte]
    exact neg_ne_zero.mpr hpy
  · intro W' hsw pre x y post hW' hxy
    have hsw' : SwapEquiv S W (W'.map (Letter.rev S)) := by
      simpa [List.map_map, Function.comp_def] using swapEquiv_map_rev S hsw
    have hW'' : W'.map (Letter.rev S) =
        pre.map (Letter.rev S) ++ Letter.rev S x :: Letter.rev S y :: post.map (Letter.rev S) := by
      simpa [List.map_append] using congrArg (List.map (Letter.rev S)) hW'
    exact h.2 (W'.map (Letter.rev S)) hsw' (pre.map (Letter.rev S)) (Letter.rev S x)
      (Letter.rev S y) (post.map (Letter.rev S)) hW'' hxy

theorem reduced_wordRev {W : List (Letter Label)} (h : Reduced S W) :
    Reduced S (wordRev S W) := by
  have h1 : Reduced S (W.map (Letter.rev S)) := reduced_map_rev S h
  constructor
  · intro x hx hq
    exact h1.1 x (List.mem_reverse.mp hx) hq
  · intro W' hsw pre x y post hW' hxy
    have hsw' : SwapEquiv S (W.map (Letter.rev S)) W'.reverse := by
      simpa [wordRev] using swapEquiv_reverse S hsw
    have hW'' : W'.reverse = post.reverse ++ y :: x :: pre.reverse := by
      simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse hW'
    have hbad := h1.2 W'.reverse hsw' post.reverse y x pre.reverse hW'' hxy.symm
    exact fun hqx => hbad (hxy ▸ hqx)

/-- Moving an available label across a leading interchangeable letter preserves availability. -/
theorem availableAtFront_cons_of_interch {A : Label} {d : Letter Label} {I : List (Letter Label)}
    (hAI : S.Interch A d.label) (hav : AvailableAtFront S A I) :
    AvailableAtFront S A (d :: I) := by
  rw [availableAtFront_iff_canMoveFront] at hav ⊢
  obtain ⟨pre, q, post, hI, hq, hinter⟩ := hav
  refine ⟨d :: pre, q, post, by rw [hI]; rfl, hq, ?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hAI
  · exact hinter x hx'

/-- Availability at the front is inherited from any prefix. -/
theorem availableAtFront_append_left {A : Label} {W₁ W₂ : List (Letter Label)}
    (hav : AvailableAtFront S A W₁) : AvailableAtFront S A (W₁ ++ W₂) := by
  rw [availableAtFront_iff_canMoveFront] at hav ⊢
  obtain ⟨pre, q, post, rfl, hq, hinter⟩ := hav
  exact ⟨pre, q, post ++ W₂, by simp [List.append_assoc], hq, hinter⟩

/-- If `A` is available at the front of `W`, then `A` occurs as a letter label in `W`. -/
theorem mem_map_label_of_availableAtFront {A : Label} {W : List (Letter Label)}
    (hav : AvailableAtFront S A W) : A ∈ W.map Letter.label := by
  rw [availableAtFront_iff_canMoveFront] at hav
  obtain ⟨pre, q, post, rfl, hq, _⟩ := hav
  exact List.mem_map.mpr ⟨q, by simp, hq⟩

/-- Every label appearing in `pre` is available at the front of `pre` when all elements of `pre`
are pairwise interchangeable with distinct labels. -/
theorem availableAtFront_of_pairwise_interch {pre : List (Letter Label)}
    (hnd : (pre.map Letter.label).Nodup)
    (hinter : ∀ x ∈ pre, ∀ y ∈ pre, x.label ≠ y.label → S.Interch x.label y.label)
    {x : Letter Label} (hx : x ∈ pre) :
    AvailableAtFront S x.label pre := by
  rw [availableAtFront_iff_canMoveFront]
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hx
  refine ⟨p₁, x, p₂, rfl, rfl, fun y hy => ?_⟩
  have hne : x.label ≠ y.label := by
    intro heq
    rw [List.map_append, List.map_cons, List.nodup_append] at hnd
    exact hnd.2.2 y.label (List.mem_map.mpr ⟨y, hy, rfl⟩) x.label
      (List.mem_cons_self) heq.symm
  exact hinter x (by simp) y (List.mem_append_left _ hy) hne

end WordRevHelpers

section ReducedWordModelDef

variable {Label : Type}

/-- Complete geometric interface (concrete reduced paths + G1–G4) for the joint length induction
of §§12–13 & §18.1. -/
structure ReducedWordModel (S : WordSystem Label) (M : Type) [Field M] [CharZero M] where
  Cut : Type
  lineF : Cut → Subfield M
  signClass : Label → Cut → M
  signClass_mem : ∀ A L, S.kind A ≠ .nonalgebraic → signClass A L ∈ lineF L
  signClass_ne : ∀ A L, S.kind A ≠ .nonalgebraic → signClass A L ≠ 0
  splitF : Letter Label → Cut → Subfield M
  splitF_label_eq : ∀ a b L, a.label = b.label → splitF a L = splitF b L
  -- Concrete realized reduced billiard paths with associative slicing, reversal, and local swaps
  Path : List (Letter Label) → Type
  startCut : ∀ {W}, Path W → Cut
  endCut : ∀ {W}, Path W → Cut
  field : ∀ {W}, Path W → Subfield M
  reduced : ∀ {W}, Path W → Reduced S W
  nil_spec : ∀ (p : Path []), startCut p = endCut p ∧ field p = lineF (startCut p)
  start_le : ∀ {W} (p : Path W), lineF (startCut p) ≤ field p
  end_le : ∀ {W} (p : Path W), lineF (endCut p) ≤ field p
  splitL : ∀ {W₁ W₂}, Path (W₁ ++ W₂) → Path W₁
  splitR : ∀ {W₁ W₂}, Path (W₁ ++ W₂) → Path W₂
  splitL_start : ∀ {W₁ W₂} (p : Path (W₁ ++ W₂)), startCut (splitL p) = startCut p
  splitR_end : ∀ {W₁ W₂} (p : Path (W₁ ++ W₂)), endCut (splitR p) = endCut p
  split_mid : ∀ {W₁ W₂} (p : Path (W₁ ++ W₂)), endCut (splitL p) = startCut (splitR p)
  split_field : ∀ {W₁ W₂} (p : Path (W₁ ++ W₂)), field p = field (splitL p) ⊔ field (splitR p)
  split_assocL : ∀ {W₁ W₂ W₃} (p : Path ((W₁ ++ W₂) ++ W₃)),
    splitL (List.append_assoc W₁ W₂ W₃ ▸ p) = splitL (splitL p)
  split_assocM : ∀ {W₁ W₂ W₃} (p : Path ((W₁ ++ W₂) ++ W₃)),
    splitL (splitR (List.append_assoc W₁ W₂ W₃ ▸ p)) = splitR (splitL p)
  split_assocR : ∀ {W₁ W₂ W₃} (p : Path ((W₁ ++ W₂) ++ W₃)),
    splitR (splitR (List.append_assoc W₁ W₂ W₃ ▸ p)) = splitR p
  splitL_nil : ∀ {W} (p : Path (W ++ [])), splitL p = List.append_nil W ▸ p
  rev : ∀ {W}, Path W → Path (wordRev S W)
  rev_start : ∀ {W} (p : Path W), startCut (rev p) = endCut p
  rev_end : ∀ {W} (p : Path W), endCut (rev p) = startCut p
  rev_field : ∀ {W} (p : Path W), field (rev p) = field p
  rev_split : ∀ {W₁ W₂} (p : Path (W₁ ++ W₂)),
    splitL (wordRev_append S W₁ W₂ ▸ rev p) = rev (splitR p) ∧
    splitR (wordRev_append S W₁ W₂ ▸ rev p) = rev (splitL p)
  swapMid : ∀ {W₁ W₂ W₂' W₃}, SwapEquiv S W₂ W₂' → Path ((W₁ ++ W₂) ++ W₃) → Path ((W₁ ++ W₂') ++ W₃)
  swapMid_field : ∀ {W₁ W₂ W₂' W₃} (h : SwapEquiv S W₂ W₂') (p : Path ((W₁ ++ W₂) ++ W₃)),
    field (swapMid h p) = field p
  swapMid_left : ∀ {W₁ W₂ W₂' W₃} (h : SwapEquiv S W₂ W₂') (p : Path ((W₁ ++ W₂) ++ W₃)),
    splitL (splitL (swapMid h p)) = splitL (splitL p)
  swapMid_right : ∀ {W₁ W₂ W₂' W₃} (h : SwapEquiv S W₂ W₂') (p : Path ((W₁ ++ W₂) ++ W₃)),
    splitR (swapMid h p) = splitR p
  swapMid_mid_field : ∀ {W₁ W₂ W₂' W₃} (h : SwapEquiv S W₂ W₂') (p : Path ((W₁ ++ W₂) ++ W₃)),
    field (splitR (splitL (swapMid h p))) = field (splitR (splitL p))
  swapMid_refl : ∀ {W₁ W₂ W₃} (p : Path ((W₁ ++ W₂) ++ W₃)),
    swapMid (swapEquiv_refl S W₂) p = p
  -- G1: Single-letter splitting, repeated nonquadric pair, nonalgebraic regularity, sign transport & independence
  single_alg_split : ∀ {a} (p : Path [a]), S.kind a.label ≠ .nonalgebraic →
    SymSplit (lineF (startCut p)) (field p) (splitF a (startCut p)) (S.kind a.label).algDeg
      (signClass a.label (startCut p))
  pair_nonquad_split : ∀ {m₁ m₂} (p : Path [m₁, m₂]) (e : ℕ) (he : 3 ≤ e),
    m₁.label = m₂.label → S.kind m₁.label = .nonquadric e he →
    SymSplitPair
      (lineF (endCut (splitL (W₁ := [m₁]) (W₂ := [m₂]) p)))
      (field (splitL (W₁ := [m₁]) (W₂ := [m₂]) p))
      (field (splitR (W₁ := [m₁]) (W₂ := [m₂]) p))
      (splitF m₁ (endCut (splitL (W₁ := [m₁]) (W₂ := [m₂]) p)))
      e (signClass m₁.label (endCut (splitL (W₁ := [m₁]) (W₂ := [m₂]) p)))
  single_nonalg_reg : ∀ {a} (p : Path [a]), S.kind a.label = .nonalgebraic →
    let _ : Algebra (↥(lineF (startCut p))) M := RingHom.toAlgebra (lineF (startCut p)).subtype
    ∀ x : M, x ∈ field p → IsAlgebraic (↥(lineF (startCut p))) x → x ∈ lineF (startCut p)
  interch_sign_transport : ∀ {b} (p : Path [b]) (A : Label),
    S.kind A ≠ .nonalgebraic → S.Interch A b.label →
    SqEq (field p) (signClass A (startCut p)) (signClass A (endCut p))
  signs_independent : ∀ L (xs : List Label), xs.Nodup →
    (∀ A ∈ xs, S.kind A ≠ .nonalgebraic) →
    SqEq (lineF L) (signProd (fun A => signClass A L) xs) 1 → xs = []
  -- G2: Algebraic transfer (§6+§9), cubic norm test (§11+§12.2), quartic sign test (§11), two-sheet even valuation (§5.3)
  alg_transfer : ∀ {m} (p : Path [m]) (e : ℕ) (he : 3 ≤ e),
    S.kind m.label = .nonquadric e he →
    ∀ (xs : List Label), xs.Nodup →
      (∀ A ∈ xs, S.kind A ≠ .nonalgebraic) →
      (∀ A ∈ xs, ∀ B ∈ xs, A ≠ B → S.Interch A B) →
      ∀ c ∈ lineF (endCut p), c ≠ 0 →
        SqEq (field p) (signProd (fun A => signClass A (startCut p)) xs) c →
        (∀ A ∈ xs, A ≠ m.label ∧ S.Interch A m.label) ∧
        SqEq (lineF (endCut p)) c (signProd (fun A => signClass A (endCut p)) xs)
  cubic_norm_test : ∀ {m₁ m₂} (p : Path [m₁, m₂]) (he3 : 3 ≤ 3),
    m₁.label = m₂.label → S.kind m₁.label = .nonquadric 3 he3 →
    let p₀ := splitL (W₁ := [m₁]) (W₂ := [m₂]) p
    let p₁ := splitR (W₁ := [m₁]) (W₂ := [m₂]) p
    let L₁ := endCut p₀
    let N₁ := splitF m₁ L₁
    ∀ (ρ₁ : Perm (Fin 3) →* (↥N₁ ≃+* ↥N₁)),
      (∀ z : ↥N₁, (∀ σ : Perm (Fin 3), ρ₁ σ z = z) → (z : M) ∈ lineF L₁) →
      (∀ z : ↥N₁, (z : M) ∈ lineF L₁ → ∀ σ : Perm (Fin 3), ρ₁ σ z = z) →
      (∀ z : ↥N₁, (z : M) ∈ field p₀ ↔ ρ₁ (swap 1 2) z = z) →
      (∀ z : ↥N₁, (z : M) ∈ field p₁ ↔ ρ₁ (swap 0 2) z = z) →
      ∀ (qs : List Label), qs.Nodup →
        (∀ A ∈ qs, S.kind A = .quadric ∧ S.Interch A m₁.label) →
        ∀ (hδ₂ : signClass m₁.label (endCut p) ∈ N₁) (t : M), t ∈ lineF L₁ →
          (cubicNorm (M := ↥N₁) ρ₁ ⟨signClass m₁.label (endCut p), hδ₂⟩ : M) ≠
            signProd (fun A => signClass A L₁) qs * t ^ 2
  quartic_sign_test : ∀ {m₁ m₂} (p : Path [m₁, m₂]) (he4 : 3 ≤ 4),
    m₁.label = m₂.label → S.kind m₁.label = .nonquadric 4 he4 →
    let p₀ := splitL (W₁ := [m₁]) (W₂ := [m₂]) p
    let p₁ := splitR (W₁ := [m₁]) (W₂ := [m₂]) p
    let L₁ := endCut p₀
    ∀ (τ : ↥(field p₀ ⊔ field p₁) ≃+* ↥(field p₀ ⊔ field p₁)),
      (∀ x (hx : x ∈ lineF L₁), (τ ⟨x, le_sup_left (a := field p₀) (b := field p₁) (end_le p₀ hx)⟩ : M) = x) →
      (∀ z, τ (τ z) = z) →
      (∀ z : ↥(field p₀ ⊔ field p₁), (z : M) ∈ field p₁ → (τ z : M) ∈ field p₀) →
      (∀ z : ↥(field p₀ ⊔ field p₁), (z : M) ∈ field p₀ → (τ z : M) ∈ field p₁) →
      ∀ (hδ₂ : signClass m₁.label (endCut p) ∈ field p₀ ⊔ field p₁),
        ¬ SqEq (field p₀ ⊔ field p₁)
            (signClass m₁.label L₁ * (τ ⟨signClass m₁.label (endCut p), hδ₂⟩ : M) *
              signClass m₁.label (endCut p)) 1
  pair_exchange_sign : ∀ {m₁ m₂} (p : Path [m₁, m₂]) (e : ℕ) (he : 3 ≤ e), 4 ≤ e →
    m₁.label = m₂.label → S.kind m₁.label = .nonquadric e he →
    let p₀ := splitL (W₁ := [m₁]) (W₂ := [m₂]) p
    let p₁ := splitR (W₁ := [m₁]) (W₂ := [m₂]) p
    let L₁ := endCut p₀
    ∀ (τ : ↥(field p₀ ⊔ field p₁) ≃+* ↥(field p₀ ⊔ field p₁)),
      (∀ x (hx : x ∈ lineF L₁), (τ ⟨x, le_sup_left (a := field p₀) (b := field p₁) (end_le p₀ hx)⟩ : M) = x) →
      (∀ z, τ (τ z) = z) →
      (∀ z : ↥(field p₀ ⊔ field p₁), (z : M) ∈ field p₁ → (τ z : M) ∈ field p₀) →
      (∀ z : ↥(field p₀ ⊔ field p₁), (z : M) ∈ field p₀ → (τ z : M) ∈ field p₁) →
      ∀ (A : Label) (hA : S.kind A ≠ .nonalgebraic),
        (τ ⟨signClass A (startCut p),
          le_sup_left (a := field p₀) (b := field p₁)
            (start_le p₀ ((splitL_start (W₁ := [m₁]) (W₂ := [m₂]) p).symm ▸ signClass_mem A (startCut p) hA))⟩ : M) =
          signClass A (endCut p)
  two_sheet_even_val : ∀ {m₁ m₂} (p : Path [m₁, m₂]) (e : ℕ) (he : 3 ≤ e), 4 ≤ e →
    m₁.label = m₂.label → S.kind m₁.label = .nonquadric e he →
    let p₀ := splitL (W₁ := [m₁]) (W₂ := [m₂]) p
    let p₁ := splitR (W₁ := [m₁]) (W₂ := [m₂]) p
    let L₁ := endCut p₀
    ∀ (b₁ : M) (hb₁ : b₁ ∈ field p₁),
      (b₁ ∈ lineF (endCut p) ∨ ∃ γ ∈ lineF L₁, b₁ = signClass m₁.label (endCut p) * γ) →
      ∀ (τ : ↥(field p₀ ⊔ field p₁) ≃+* ↥(field p₀ ⊔ field p₁)),
        (∀ x (hx : x ∈ lineF L₁), (τ ⟨x, le_sup_left (a := field p₀) (b := field p₁) (end_le p₀ hx)⟩ : M) = x) →
        (∀ z, τ (τ z) = z) →
        (∀ z : ↥(field p₀ ⊔ field p₁), (z : M) ∈ field p₁ → (τ z : M) ∈ field p₀) →
        (∀ z : ↥(field p₀ ⊔ field p₁), (z : M) ∈ field p₀ → (τ z : M) ∈ field p₁) →
        ∀ v : ↥(field p₀ ⊔ field p₁),
          (v : M) ^ 2 = (τ ⟨b₁, le_sup_right (a := field p₀) (b := field p₁) hb₁⟩ : M) * b₁ →
          τ v = v
  -- G3: Quadric power norm (§§7–9)
  quadric_power_norm_zero_of_span : ∀ {b} (p : Path [b]), S.kind b.label = .quadric →
    ∀ (τ₁ : ↥(field p) ≃+* ↥(field p)),
      (∀ x (hx : x ∈ lineF (endCut p)), (τ₁ ⟨x, end_le p hx⟩ : M) = x) →
      τ₁ ≠ RingEquiv.refl ↥(field p) →
      ∀ (f : M) (hfL : f ∈ lineF (startCut p)), f ≠ 0 →
        (∃ (qs : List Label), qs.Nodup ∧ (∀ q ∈ qs, S.kind q = .quadric) ∧
          SqEq (lineF (endCut p))
            (f * (τ₁ ⟨f, start_le p hfL⟩ : M))
            (signProd (fun A => signClass A (endCut p)) qs)) →
        SqEq (lineF (endCut p)) (f * (τ₁ ⟨f, start_le p hfL⟩ : M)) 1
  quadric_power_norm_interch : ∀ {b} (p : Path [b]), S.kind b.label = .quadric →
    ∀ (τ₁ : ↥(field p) ≃+* ↥(field p)),
      (∀ x (hx : x ∈ lineF (endCut p)), (τ₁ ⟨x, end_le p hx⟩ : M) = x) →
      τ₁ ≠ RingEquiv.refl ↥(field p) →
      ∀ (xs : List Label), xs.Nodup →
        (∀ A ∈ xs, S.kind A ≠ .nonalgebraic) →
        (∀ A ∈ xs, ∀ B ∈ xs, A ≠ B → S.Interch A B) →
        ∀ (hfH : signProd (fun A => signClass A (startCut p)) xs ∈ field p),
          SqEq (lineF (endCut p))
            (signProd (fun A => signClass A (startCut p)) xs *
              (τ₁ ⟨signProd (fun A => signClass A (startCut p)) xs, hfH⟩ : M)) 1 →
          ∀ A ∈ xs, A ≠ b.label → S.Interch A b.label
  -- G4: Nonalgebraic transfer (§§13.2–13.3)
  nonalg_transfer : ∀ {m} (p : Path [m]), S.kind m.label = .nonalgebraic →
    ∀ (xs : List Label), xs.Nodup →
      (∀ A ∈ xs, S.kind A ≠ .nonalgebraic) →
      (∀ A ∈ xs, ∀ B ∈ xs, A ≠ B → S.Interch A B) →
      ∀ c ∈ lineF (endCut p), c ≠ 0 →
        SqEq (field p) (signProd (fun A => signClass A (startCut p)) xs) c →
        (∀ A ∈ xs, S.Interch A m.label) ∧
        SqEq (lineF (endCut p)) c (signProd (fun A => signClass A (endCut p)) xs)

section ModelCoreHelpers

variable {S : WordSystem Label} {M : Type} [Field M] [CharZero M] (rm : ReducedWordModel S M)

/-- Transport a path along a word equality. -/
def ReducedWordModel.castPath {W₁ W₂ : List (Letter Label)} (h : W₁ = W₂) (p : rm.Path W₁) :
    rm.Path W₂ := h ▸ p

@[simp] theorem ReducedWordModel.startCut_castPath {W₁ W₂ : List (Letter Label)} (h : W₁ = W₂)
    (p : rm.Path W₁) : rm.startCut (rm.castPath h p) = rm.startCut p := by cases h; rfl

@[simp] theorem ReducedWordModel.endCut_castPath {W₁ W₂ : List (Letter Label)} (h : W₁ = W₂)
    (p : rm.Path W₁) : rm.endCut (rm.castPath h p) = rm.endCut p := by cases h; rfl

@[simp] theorem ReducedWordModel.field_castPath {W₁ W₂ : List (Letter Label)} (h : W₁ = W₂)
    (p : rm.Path W₁) : rm.field (rm.castPath h p) = rm.field p := by cases h; rfl

@[simp] theorem ReducedWordModel.castPath_castPath {W₁ W₂ W₃ : List (Letter Label)}
    (h₁ : W₁ = W₂) (h₂ : W₂ = W₃) (p : rm.Path W₁) :
    rm.castPath h₂ (rm.castPath h₁ p) = rm.castPath (h₁.trans h₂) p := by cases h₁; cases h₂; rfl

@[simp] theorem ReducedWordModel.castPath_rfl {W : List (Letter Label)} (p : rm.Path W) :
    rm.castPath rfl p = p := rfl

/-- First-letter and tail subpaths of `a :: U`. -/
def ReducedWordModel.headPath {a : Letter Label} {U : List (Letter Label)} (p : rm.Path (a :: U)) :
    rm.Path [a] := rm.splitL (W₁ := [a]) (W₂ := U) p

def ReducedWordModel.tailPath {a : Letter Label} {U : List (Letter Label)} (p : rm.Path (a :: U)) :
    rm.Path U := rm.splitR (W₁ := [a]) (W₂ := U) p

/-- Initial prefix and last-letter subpaths of `U ++ [c]`. -/
def ReducedWordModel.initPath {U : List (Letter Label)} {c : Letter Label} (p : rm.Path (U ++ [c])) :
    rm.Path U := rm.splitL (W₁ := U) (W₂ := [c]) p

def ReducedWordModel.lastPath {U : List (Letter Label)} {c : Letter Label} (p : rm.Path (U ++ [c])) :
    rm.Path [c] := rm.splitR (W₁ := U) (W₂ := [c]) p

@[simp] theorem ReducedWordModel.headPath_start {a : Letter Label} {U : List (Letter Label)}
    (p : rm.Path (a :: U)) : rm.startCut (rm.headPath p) = rm.startCut p :=
  rm.splitL_start (W₁ := [a]) (W₂ := U) p

@[simp] theorem ReducedWordModel.tailPath_end {a : Letter Label} {U : List (Letter Label)}
    (p : rm.Path (a :: U)) : rm.endCut (rm.tailPath p) = rm.endCut p :=
  rm.splitR_end (W₁ := [a]) (W₂ := U) p

theorem ReducedWordModel.head_tail_mid {a : Letter Label} {U : List (Letter Label)}
    (p : rm.Path (a :: U)) : rm.endCut (rm.headPath p) = rm.startCut (rm.tailPath p) :=
  rm.split_mid (W₁ := [a]) (W₂ := U) p

theorem ReducedWordModel.head_tail_field {a : Letter Label} {U : List (Letter Label)}
    (p : rm.Path (a :: U)) : rm.field p = rm.field (rm.headPath p) ⊔ rm.field (rm.tailPath p) :=
  rm.split_field (W₁ := [a]) (W₂ := U) p

@[simp] theorem ReducedWordModel.initPath_start {U : List (Letter Label)} {c : Letter Label}
    (p : rm.Path (U ++ [c])) : rm.startCut (rm.initPath p) = rm.startCut p := rm.splitL_start p

@[simp] theorem ReducedWordModel.lastPath_end {U : List (Letter Label)} {c : Letter Label}
    (p : rm.Path (U ++ [c])) : rm.endCut (rm.lastPath p) = rm.endCut p := rm.splitR_end p

theorem ReducedWordModel.init_last_mid {U : List (Letter Label)} {c : Letter Label}
    (p : rm.Path (U ++ [c])) : rm.endCut (rm.initPath p) = rm.startCut (rm.lastPath p) :=
  rm.split_mid p

theorem ReducedWordModel.init_last_field {U : List (Letter Label)} {c : Letter Label}
    (p : rm.Path (U ++ [c])) : rm.field p = rm.field (rm.initPath p) ⊔ rm.field (rm.lastPath p) :=
  rm.split_field p

/-- Whole-word swap preserving startCut, endCut, and field. -/
def ReducedWordModel.swapWhole {W W' : List (Letter Label)} (hsw : SwapEquiv S W W')
    (p : rm.Path W) : rm.Path W' :=
  rm.castPath (by simp) (rm.swapMid (W₁ := []) (W₃ := []) hsw (rm.castPath (by simp) p))

theorem ReducedWordModel.swapWhole_field {W W' : List (Letter Label)} (hsw : SwapEquiv S W W')
    (p : rm.Path W) : rm.field (rm.swapWhole hsw p) = rm.field p := by
  simp [ReducedWordModel.swapWhole, rm.swapMid_field]

theorem ReducedWordModel.swapWhole_start {W W' : List (Letter Label)} (hsw : SwapEquiv S W W')
    (p : rm.Path W) : rm.startCut (rm.swapWhole hsw p) = rm.startCut p := by
  let p0 : rm.Path (([] ++ W) ++ []) := rm.castPath (by simp) p
  have h1 := congrArg rm.startCut (rm.swapMid_left (W₁ := []) (W₃ := []) hsw p0)
  rw [rm.splitL_start, rm.splitL_start, rm.splitL_start, rm.splitL_start] at h1
  simpa [ReducedWordModel.swapWhole, p0] using h1

theorem ReducedWordModel.swapWhole_end {W W' : List (Letter Label)} (hsw : SwapEquiv S W W')
    (p : rm.Path W) : rm.endCut (rm.swapWhole hsw p) = rm.endCut p := by
  let p0 : rm.Path (([] ++ W) ++ []) := rm.castPath (by simp) p
  have h1 := congrArg rm.endCut (rm.swapMid_right (W₁ := []) (W₃ := []) hsw p0)
  rw [rm.splitR_end, rm.splitR_end] at h1
  simpa [ReducedWordModel.swapWhole, p0] using h1

/-- Tail swap of `a :: U` to `a :: U'` preserving `headPath` identically, `endCut`, `field`,
and `field (tailPath)`. -/
def ReducedWordModel.swapTail {a : Letter Label} {U U' : List (Letter Label)}
    (hsw : SwapEquiv S U U') (p : rm.Path (a :: U)) : rm.Path (a :: U') :=
  rm.castPath (by simp) (rm.swapMid (W₁ := [a]) (W₃ := []) hsw (rm.castPath (by simp) p))

theorem ReducedWordModel.swapTail_field {a : Letter Label} {U U' : List (Letter Label)}
    (hsw : SwapEquiv S U U') (p : rm.Path (a :: U)) :
    rm.field (rm.swapTail hsw p) = rm.field p := by
  simp [ReducedWordModel.swapTail, rm.swapMid_field]

theorem ReducedWordModel.swapTail_head {a : Letter Label} {U U' : List (Letter Label)}
    (hsw : SwapEquiv S U U') (p : rm.Path (a :: U)) :
    rm.headPath (rm.swapTail hsw p) = rm.headPath p := by
  let p0 : rm.Path (([a] ++ U) ++ []) := rm.castPath (by simp) p
  have hL := rm.swapMid_left (W₁ := [a]) (W₃ := []) hsw p0
  have h1 : rm.splitL (rm.swapMid (W₁ := [a]) (W₃ := []) hsw p0) = rm.swapTail hsw p := by
    exact rm.splitL_nil _
  have h2 : rm.splitL p0 = p := by
    change rm.splitL p0 = rm.castPath rfl p
    rw [rm.splitL_nil]
    exact rm.castPath_castPath _ _ p
  rw [h1, h2] at hL
  exact hL

theorem ReducedWordModel.swapTail_tail_field {a : Letter Label} {U U' : List (Letter Label)}
    (hsw : SwapEquiv S U U') (p : rm.Path (a :: U)) :
    rm.field (rm.tailPath (rm.swapTail hsw p)) = rm.field (rm.tailPath p) := by
  let p0 : rm.Path (([a] ++ U) ++ []) := rm.castPath (by simp) p
  have hM := rm.swapMid_mid_field (W₁ := [a]) (W₃ := []) hsw p0
  have h1 : rm.splitL (rm.swapMid (W₁ := [a]) (W₃ := []) hsw p0) = rm.swapTail hsw p := by
    exact rm.splitL_nil _
  have h2 : rm.splitL p0 = p := by
    change rm.splitL p0 = rm.castPath rfl p
    rw [rm.splitL_nil]
    exact rm.castPath_castPath _ _ p
  rw [h1, h2] at hM
  exact hM

theorem ReducedWordModel.swapTail_end {a : Letter Label} {U U' : List (Letter Label)}
    (hsw : SwapEquiv S U U') (p : rm.Path (a :: U)) :
    rm.endCut (rm.swapTail hsw p) = rm.endCut p := by
  let p0 : rm.Path (([a] ++ U) ++ []) := rm.castPath (by simp) p
  have hR := congrArg rm.endCut (rm.swapMid_right (W₁ := [a]) (W₃ := []) hsw p0)
  rw [rm.splitR_end, rm.splitR_end] at hR
  simpa [ReducedWordModel.swapTail, p0] using hR

theorem ReducedWordModel.swapTail_refl {a : Letter Label} {U : List (Letter Label)}
    (p : rm.Path (a :: U)) : rm.swapTail (swapEquiv_refl S U) p = p := by
  dsimp only [ReducedWordModel.swapTail]
  rw [rm.swapMid_refl, rm.castPath_castPath]
  rfl

/-- `signProd` of algebraic labels at cut `L` lies in `lineF L` and is nonzero. -/
theorem ReducedWordModel.signProd_mem (L : rm.Cut) {xs : List Label}
    (halg : ∀ A ∈ xs, S.kind A ≠ .nonalgebraic) :
    signProd (fun A => rm.signClass A L) xs ∈ rm.lineF L := by
  induction xs with
  | nil => exact (rm.lineF L).one_mem
  | cons a xs ih =>
    simp only [signProd_cons]
    exact (rm.lineF L).mul_mem (rm.signClass_mem a L (halg a List.mem_cons_self))
      (ih fun b hb => halg b (List.mem_cons_of_mem a hb))

theorem ReducedWordModel.signProd_ne (L : rm.Cut) {xs : List Label}
    (halg : ∀ A ∈ xs, S.kind A ≠ .nonalgebraic) :
    signProd (fun A => rm.signClass A L) xs ≠ 0 := by
  induction xs with
  | nil => exact one_ne_zero
  | cons a xs ih =>
    simp only [signProd_cons]
    exact mul_ne_zero (rm.signClass_ne a L (halg a List.mem_cons_self))
      (ih fun b hb => halg b (List.mem_cons_of_mem a hb))

/-- Right-side single algebraic splitting (from `rev` + `single_alg_split`). -/
theorem ReducedWordModel.single_alg_split_right {a : Letter Label} (p : rm.Path [a])
    (halg : S.kind a.label ≠ .nonalgebraic) :
    SymSplit (rm.lineF (rm.endCut p)) (rm.field p) (rm.splitF a (rm.endCut p))
      (S.kind a.label).algDeg (rm.signClass a.label (rm.endCut p)) := by
  let q : rm.Path [Letter.rev S a] := rm.rev p
  have hs := rm.single_alg_split q (by simpa using halg)
  have hst : rm.startCut q = rm.endCut p := rm.rev_start p
  have hfd : rm.field q = rm.field p := rm.rev_field p
  rw [hst, hfd, rm.splitF_label_eq (Letter.rev S a) a _ rfl] at hs
  exact hs

/-- Right-side single nonalgebraic regularity (from `rev` + `single_nonalg_reg`). -/
theorem ReducedWordModel.single_nonalg_reg_right {a : Letter Label} (p : rm.Path [a])
    (hna : S.kind a.label = .nonalgebraic) :
    let _ : Algebra (↥(rm.lineF (rm.endCut p))) M := RingHom.toAlgebra (rm.lineF (rm.endCut p)).subtype
    ∀ x : M, x ∈ rm.field p → IsAlgebraic (↥(rm.lineF (rm.endCut p))) x → x ∈ rm.lineF (rm.endCut p) := by
  let q : rm.Path [Letter.rev S a] := rm.rev p
  have h := rm.single_nonalg_reg q (by simpa using hna)
  have hst : rm.startCut q = rm.endCut p := rm.rev_start p
  have hfd : rm.field q = rm.field p := rm.rev_field p
  rw [hst, hfd] at h
  exact h

/-- Non-self-transfer for a nonquadric mirror (§9.1): immediate corollary of `alg_transfer`. -/
theorem ReducedWordModel.no_self_transfer {m : Letter Label} (p : rm.Path [m])
    {e : ℕ} {he : 3 ≤ e} (hm : S.kind m.label = .nonquadric e he) :
    ¬ ∃ c ∈ rm.lineF (rm.endCut p), c ≠ 0 ∧ SqEq (rm.field p) (rm.signClass m.label (rm.startCut p)) c := by
  rintro ⟨c, hc, hc0, hsq⟩
  have htr := rm.alg_transfer p e he hm [m.label] (List.nodup_singleton _)
    (fun A hA => by rw [List.mem_singleton.mp hA, hm]; intro hc'; cases hc')
    (fun A hA B hB hne => absurd ((List.mem_singleton.mp hA).trans (List.mem_singleton.mp hB).symm) hne)
    c hc hc0 (by simpa [signProd] using hsq)
  exact (htr.1 m.label (List.mem_singleton_self _)).1 rfl

/-- Transport of a `signProd` of algebraic labels all interchangeable with `b` across `[b]`. -/
theorem ReducedWordModel.interch_signProd_transport {b : Letter Label} (p : rm.Path [b])
    {xs : List Label} (halg : ∀ A ∈ xs, S.kind A ≠ .nonalgebraic)
    (hinter : ∀ A ∈ xs, S.Interch A b.label) :
    SqEq (rm.field p) (signProd (fun A => rm.signClass A (rm.startCut p)) xs)
      (signProd (fun A => rm.signClass A (rm.endCut p)) xs) := by
  induction xs with
  | nil => exact sqEq_refl (rm.field p) 1
  | cons a xs ih =>
    simp only [signProd_cons]
    exact sqEq_mul
      (rm.interch_sign_transport p a (halg a List.mem_cons_self) (hinter a List.mem_cons_self))
      (ih (fun c hc => halg c (List.mem_cons_of_mem a hc)) (fun c hc => hinter c (List.mem_cons_of_mem a hc)))

/-- Transport of a single algebraic sign class across a whole path all of whose letters interchange with `A`. -/
theorem ReducedWordModel.interch_sign_transport_path {W : List (Letter Label)} (p : rm.Path W)
    {A : Label} (halg : S.kind A ≠ .nonalgebraic) (hinter : ∀ x ∈ W, S.Interch A x.label) :
    SqEq (rm.field p) (rm.signClass A (rm.startCut p)) (rm.signClass A (rm.endCut p)) := by
  induction W with
  | nil =>
    rw [(rm.nil_spec p).1]
    exact sqEq_refl _ _
  | cons b U ih =>
    have h1 := rm.interch_sign_transport (rm.headPath p) A halg (hinter b List.mem_cons_self)
    have h2 := ih (rm.tailPath p) (fun x hx => hinter x (List.mem_cons_of_mem b hx))
    rw [rm.headPath_start] at h1
    rw [← rm.head_tail_mid p, rm.tailPath_end] at h2
    rw [rm.head_tail_field p]
    exact sqEq_trans (sqEq_mono le_sup_left h1) (sqEq_mono le_sup_right h2)

/-- If `a` is a quadric, its sign class `signClass a.label (startCut p)` becomes a square in `field p`. -/
theorem ReducedWordModel.quadric_sign_sq_in_step {a : Letter Label} (p : rm.Path [a])
    (hq : S.kind a.label = .quadric) :
    ∃ d ∈ rm.field p, d ^ 2 = rm.signClass a.label (rm.startCut p) := by
  have hs := rm.single_alg_split p (by rw [hq]; intro h; cases h)
  rw [hq] at hs
  obtain ⟨_, ⟨d, hdH, _, hd2, _⟩, _⟩ := hs.quadratic_eq_and_sq_cases
  exact ⟨d, hdH, hd2⟩

/-- Reverse direction of Assertion 4 (`LineKernel`): every element of `V(W)` becomes a square in `field p`! -/
theorem ReducedWordModel.inQuadSpan_to_square {W : List (Letter Label)} (p : rm.Path W) {y : M}
    (hspan : InQuadSpan S (fun A => rm.signClass A (rm.startCut p)) (rm.lineF (rm.startCut p)) W y) :
    ∃ w ∈ rm.field p, w ^ 2 = y := by
  obtain ⟨xs, _, hxs, ⟨r, hrL₀, _, hy⟩⟩ := hspan
  have hsingle : ∀ A ∈ xs, ∃ w ∈ rm.field p, w ^ 2 = rm.signClass A (rm.startCut p) := by
    intro A hA
    have ⟨hAq, hAav⟩ := hxs A hA
    obtain ⟨W', hsw, q, R, rfl, hq⟩ := hAav
    let p' : rm.Path (q :: R) := rm.swapWhole hsw p
    obtain ⟨d, hdH, hd2⟩ := rm.quadric_sign_sq_in_step (rm.headPath p') (hq ▸ hAq)
    refine ⟨d, ?_, ?_⟩
    · rw [← rm.swapWhole_field hsw p, rm.head_tail_field p']
      exact le_sup_left (a := rm.field (rm.headPath p')) (b := rm.field (rm.tailPath p')) hdH
    · rw [hd2, hq, rm.headPath_start, rm.swapWhole_start]
  have hprod : ∀ ys : List Label, (∀ A ∈ ys, ∃ w ∈ rm.field p, w ^ 2 = rm.signClass A (rm.startCut p)) →
      ∃ w ∈ rm.field p, w ^ 2 = signProd (fun A => rm.signClass A (rm.startCut p)) ys := by
    intro ys hys
    induction ys with
    | nil => exact ⟨1, (rm.field p).one_mem, by simp [signProd]⟩
    | cons a ys ih =>
      obtain ⟨w₁, hw₁, h1⟩ := hys a List.mem_cons_self
      obtain ⟨w₂, hw₂, h2⟩ := ih fun b hb => hys b (List.mem_cons_of_mem a hb)
      exact ⟨w₁ * w₂, (rm.field p).mul_mem hw₁ hw₂, by simp only [signProd_cons, mul_pow, h1, h2]⟩
  obtain ⟨w, hwE, hw2⟩ := hprod xs hsingle
  exact ⟨r * w, (rm.field p).mul_mem (rm.start_le p hrL₀) hwE, by rw [mul_pow, hw2, hy]⟩

/-! ### The Five Simultaneous Induction Assertions (§§12.2–12.4, §13.4, §18.1) -/

/-- Assertion 0: Nonalgebraic first letter is freely adjoined over the suffix. -/
def NonalgFreeAt (N : ℕ) : Prop :=
  ∀ {a : Letter Label} {U : List (Letter Label)} (p : rm.Path (a :: U)),
    (a :: U).length ≤ N → S.kind a.label = .nonalgebraic →
    FreeOver (rm.lineF (rm.endCut (rm.headPath p))) (rm.field (rm.headPath p)) (rm.field (rm.tailPath p))

/-- Assertion 1: Algebraic first letter retains its full `S_m` (or residual `S_{e-1}`) splitting over the suffix. -/
def AlgSplitAt (N : ℕ) : Prop :=
  ∀ {a : Letter Label} {U : List (Letter Label)} (p : rm.Path (a :: U)),
    (a :: U).length ≤ N → S.kind a.label ≠ .nonalgebraic →
    let L₁ := rm.endCut (rm.headPath p)
    let E_U := rm.field (rm.tailPath p)
    (¬ AvailableAtFront S a.label U →
      SymSplit E_U (rm.field p) (rm.splitF a L₁ ⊔ E_U) (S.kind a.label).algDeg (rm.signClass a.label L₁) ∧
      ∀ z : M, z ∈ rm.splitF a L₁ → z ∈ E_U → z ∈ rm.lineF L₁) ∧
    (AvailableAtFront S a.label U →
      ∃ (e : ℕ) (he : 3 ≤ e), S.kind a.label = .nonquadric e he ∧
        SymSplit E_U (rm.field p) (rm.splitF a L₁ ⊔ E_U) (e - 1) (rm.signClass a.label L₁) ∧
        ∀ (a' : Letter Label) (R : List (Letter Label)) (hsw : SwapEquiv S U (a' :: R)),
          a'.label = a.label →
          ∀ z : M, z ∈ rm.splitF a L₁ → z ∈ E_U →
            z ∈ rm.field (rm.headPath (rm.tailPath (rm.swapTail hsw p))))

/-- Assertion 2: Opposite algebraic ends have disjoint splitting fields over the middle,
except when `a.label = c.label` and every letter of `I` interchanges with `a.label`. -/
def OppEndsAt (N : ℕ) : Prop :=
  ∀ {a c : Letter Label} {I : List (Letter Label)} (p : rm.Path (a :: (I ++ [c]))),
    (a :: (I ++ [c])).length ≤ N →
    S.kind a.label ≠ .nonalgebraic → S.kind c.label ≠ .nonalgebraic →
    ¬ (a.label = c.label ∧ ∀ x ∈ I, S.Interch a.label x.label) →
    let L₁ := rm.endCut (rm.headPath p)
    let pI := rm.initPath (rm.tailPath p)
    let E_I := rm.field pI
    let L₂ := rm.endCut pI
    ∀ z : M, z ∈ rm.splitF a L₁ ⊔ E_I → z ∈ rm.splitF c L₂ ⊔ E_I → z ∈ E_I

/-- Assertion 3: Marked kernel of a leading nonquadric mirror (§12.2, §12.4). -/
def MarkedKernelAt (N : ℕ) : Prop :=
  ∀ {m : Letter Label} {U : List (Letter Label)} (p : rm.Path (m :: U)) (e : ℕ) (he : 3 ≤ e),
    (m :: U).length ≤ N → S.kind m.label = .nonquadric e he →
    let p₀ := rm.headPath p
    let L₀ := rm.startCut p
    let L₁ := rm.endCut p₀
    let H := rm.field p₀
    ∀ y ∈ H, y ≠ 0 → (∃ w ∈ rm.field p, w ^ 2 = y) →
      (¬ AvailableAtFront S m.label U →
        InQuadSpan S (fun A => rm.signClass A L₁) H U y) ∧
      (AvailableAtFront S m.label U → e = 3 →
        InQuadSpan S (fun A => rm.signClass A L₁) H U y ∨
        InQuadSpan S (fun A => rm.signClass A L₁) H U (y * rm.signClass m.label L₁)) ∧
      (AvailableAtFront S m.label U → 4 ≤ e →
        InQuadSpan S (fun A => rm.signClass A L₁) H U y ∨
        (e = 4 ∧ ∀ (m' : Letter Label) (R : List (Letter Label)) (_ : SwapEquiv S U (m' :: R)),
          m'.label = m.label →
          ¬ AvailableAtFront S m.label R ∧
          ∃ (qs : List Label), qs.Nodup ∧ qs ≠ [] ∧
            (∀ A ∈ qs, S.kind A = .quadric ∧ AvailableAtFront S A R) ∧
            SqEq H y (rm.signClass m.label L₁ * signProd (fun A => rm.signClass A L₀) qs)))

/-- Assertion 4: Line kernel of the initial line field in `field p` is precisely `V(W)`. -/
def LineKernelAt (N : ℕ) : Prop :=
  ∀ {W : List (Letter Label)} (p : rm.Path W), W.length ≤ N →
    ∀ y ∈ rm.lineF (rm.startCut p), y ≠ 0 →
      ((∃ w ∈ rm.field p, w ^ 2 = y) ↔
        InQuadSpan S (fun A => rm.signClass A (rm.startCut p)) (rm.lineF (rm.startCut p)) W y)

/-- All five assertions through length `N`. -/
def IndAll (N : ℕ) : Prop :=
  NonalgFreeAt rm N ∧ AlgSplitAt rm N ∧ OppEndsAt rm N ∧ MarkedKernelAt rm N ∧ LineKernelAt rm N

end ModelCoreHelpers

end ReducedWordModelDef

end Ivrii.Formal
