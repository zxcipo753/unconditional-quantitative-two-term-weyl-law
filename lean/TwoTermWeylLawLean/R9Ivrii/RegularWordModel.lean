module

public import TwoTermWeylLawLean.R9Ivrii.LowDegreeFour

/-! # A reduced-word model for chains of regular extensions

Each interval stores its actual compositum, including one cut field for each empty interval.
Reversal and slicing are changes of indices. The two linear-disjointness conditions are
imposed at the two boundaries of each nonempty interval.
-/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.RegularWord

variable {M : Type} [Field M] [CharZero M]

def system : WordSystem Unit where
  kind _ := .nonalgebraic
  Interch _ _ := False
  interch_symm := id
  interch_irrefl _ := id

abbrev Word := List (Letter Unit)

theorem unavailable (a : Unit) (h : system.kind a ≠ .nonalgebraic) : False := h rfl

theorem no_labels {xs : List Unit} (h : ∀ a ∈ xs, system.kind a ≠ .nonalgebraic) :
    xs = [] := by
  cases xs with
  | nil => rfl
  | cons a xs => exact (h a List.mem_cons_self rfl).elim

theorem no_swap {U V : Word} (h : SwapEquiv system U V) : U = V := by
  induction h with
  | refl => rfl
  | tail _ hs _ => cases hs with | swap _ _ _ _ he => exact False.elim he

structure Chain (M : Type) [Field M] [CharZero M] (W : Word) where
  fld : ℤ → ℤ → Subfield M
  glue : ∀ i j k : ℤ, 0 ≤ i → i ≤ j → j ≤ k → k ≤ W.length →
    fld i k = fld i j ⊔ fld j k
  left : ∀ i k : ℤ, 0 ≤ i → i < k → k ≤ W.length →
    FreeOver (fld (i+1) (i+1)) (fld i (i+1)) (fld (i+1) k)
  right : ∀ i k : ℤ, 0 ≤ i → i < k → k ≤ W.length →
    FreeOver (fld (k-1) (k-1)) (fld (k-1) k) (fld i (k-1))

namespace Chain
variable {U V W : Word}

theorem ext {p q : Chain M W} (he : ∀ i j, p.fld i j = q.fld i j) : p = q := by
  cases p
  cases q
  congr
  exact funext fun i => funext fun j => he i j

theorem cast_fld (h : U = V) (p : Chain M U) (i j : ℤ) :
    (h ▸ p : Chain M V).fld i j = p.fld i j := by cases h; rfl

def first (p : Chain M (U ++ V)) : Chain M U where
  fld := p.fld
  glue i j k hi hij hjk hk := p.glue i j k hi hij hjk (by simp; omega)
  left i k hi hik hk := p.left i k hi hik (by simp; omega)
  right i k hi hik hk := p.right i k hi hik (by simp; omega)

def last (p : Chain M (U ++ V)) : Chain M V where
  fld i j := p.fld (U.length+i) (U.length+j)
  glue i j k hi hij hjk hk := p.glue _ _ _ (by omega) (by omega) (by omega) (by simp; omega)
  left i k hi hik hk := by
    simpa only [add_assoc] using p.left (U.length+i) (U.length+k) (by omega)
      (by omega) (by simp; omega)
  right i k hi hik hk := by
    simpa only [add_sub_assoc] using p.right (U.length+i) (U.length+k) (by omega)
      (by omega) (by simp; omega)

def flip (p : Chain M W) : Chain M (wordRev system W) where
  fld i j := p.fld (W.length-j) (W.length-i)
  glue i j k hi hij hjk hk := by
    simp only [wordRev_length] at hk
    rw [sup_comm]
    exact p.glue _ _ _ (by omega) (by omega) (by omega) (by omega)
  left i k hi hik hk := by
    simp only [wordRev_length] at hk
    simpa only [sub_add_eq_sub_sub] using p.right (W.length-k) (W.length-i)
      (by omega) (by omega) (by omega)
  right i k hi hik hk := by
    simp only [wordRev_length] at hk
    rw [show (W.length : ℤ) - (k-1) = W.length-k+1 by omega]
    exact p.left _ _ (by omega) (by omega) (by omega)

def swap {V' : Word} (h : SwapEquiv system V V') (p : Chain M ((U ++ V) ++ W)) :
    Chain M ((U ++ V') ++ W) := (no_swap h) ▸ p

theorem start_le (p : Chain M W) : p.fld 0 0 ≤ p.fld 0 W.length :=
  sup_eq_right.mp (p.glue 0 0 W.length le_rfl le_rfl (by omega) le_rfl).symm

theorem end_le (p : Chain M W) : p.fld W.length W.length ≤ p.fld 0 W.length :=
  sup_eq_left.mp (p.glue 0 W.length W.length (by omega) (by omega) le_rfl le_rfl).symm

theorem regular {a : Letter Unit} (p : Chain M [a]) :
    ∀ y ∈ p.fld 0 1, IsAlgebraic (p.fld 0 0) y → y ∈ p.fld 0 0 :=
  (p.right 0 1 le_rfl (by decide) le_rfl).hreg

theorem transfer {a : Letter Unit} (p : Chain M [a]) (xs : List Unit)
    (ha : ∀ A ∈ xs, system.kind A ≠ .nonalgebraic)
    (c : M) (hc : c ∈ p.fld 1 1) (hn : c ≠ 0)
    (hs : SqEq (p.fld 0 1) (signProd (fun _ : Unit => (1 : M)) xs) c) :
    (∀ A ∈ xs, system.Interch A a.label) ∧
    SqEq (p.fld 1 1) c (signProd (fun _ : Unit => (1 : M)) xs) := by
  obtain rfl := no_labels ha
  obtain ⟨z,hz,he⟩ := (sqEq_one_iff hn).mp (sqEq_symm hs)
  have hmem : z^2 ∈ p.fld 1 1 := by rw [he]; exact hc
  have hr : ∀ y ∈ p.fld 0 1, IsAlgebraic (p.fld 1 1) y → y ∈ p.fld 1 1 :=
    (p.left 0 1 le_rfl (by decide) le_rfl).hreg
  exact ⟨by simp,(sqEq_one_iff hn).mpr ⟨z,hr z hz
    (IsAlgebraic.of_pow (n := 2) (by decide) (algebraic_of_mem hmem)),he⟩⟩

end Chain

def model (M : Type) [Field M] [CharZero M] : ReducedWordModel system M where
  Cut := Subfield M
  lineF := id
  signClass _ _ := 1
  signClass_mem _ _ h := (h rfl).elim
  signClass_ne _ _ _ := one_ne_zero
  splitF _ := id
  splitF_label_eq _ _ _ _ := rfl
  Path := Chain M
  startCut p := p.fld 0 0
  endCut {W} p := p.fld W.length W.length
  field {W} p := p.fld 0 W.length
  reduced _ := by
    constructor
    · intro _ _ h; cases h
    · intro _ _ _ _ _ _ _ _ h; cases h
  nil_spec p := ⟨rfl,rfl⟩
  start_le p := p.start_le
  end_le p := p.end_le
  splitL := Chain.first
  splitR := Chain.last
  splitL_start _ := rfl
  splitR_end := by intros; simp [Chain.last]
  split_mid := by intros; simp [Chain.last,Chain.first]
  split_field {U V} p := by
    simp only [Chain.first,Chain.last,add_zero,List.length_append,Nat.cast_add]
    exact p.glue _ _ _ le_rfl (by omega) (by omega) (by simp)
  split_assocL := by intros; apply Chain.ext; intros; exact Chain.cast_fld _ _ _ _
  split_assocM := by intros; apply Chain.ext; intros; exact Chain.cast_fld _ _ _ _
  split_assocR := by
    intros
    apply Chain.ext
    intros
    simp only [Chain.last,Chain.cast_fld,List.length_append,Nat.cast_add,add_assoc]
  splitL_nil := by intro W p; apply Chain.ext; intros; exact (Chain.cast_fld (List.append_nil W) p _ _).symm
  rev := Chain.flip
  rev_start _ := by simp [Chain.flip]
  rev_end _ := by simp [Chain.flip]
  rev_field _ := by simp [Chain.flip]
  rev_split := by
    intros
    constructor <;> apply Chain.ext <;> intros <;>
      simp only [Chain.flip,Chain.last,Chain.first,Chain.cast_fld,wordRev_length,
        List.length_append,Nat.cast_add] <;> congr 1 <;> omega
  swapMid := Chain.swap
  swapMid_field := by intro _ _ _ _ h p; obtain rfl := no_swap h; rfl
  swapMid_left := by intro _ _ _ _ h p; obtain rfl := no_swap h; rfl
  swapMid_right := by intro _ _ _ _ h p; obtain rfl := no_swap h; rfl
  swapMid_mid_field := by intro _ _ _ _ h p; obtain rfl := no_swap h; rfl
  swapMid_refl _ := rfl
  single_alg_split _ h := (h rfl).elim
  pair_nonquad_split _ _ _ _ h := by cases h
  single_nonalg_reg p _ := p.regular
  interch_sign_transport _ _ h := (h rfl).elim
  signs_independent _ _ _ ha _ := no_labels ha
  alg_transfer _ _ _ h := by cases h
  cubic_norm_test _ _ _ h := by cases h
  quartic_sign_test _ _ _ h := by cases h
  pair_exchange_sign _ _ _ _ _ h := by cases h
  two_sheet_even_val _ _ _ _ _ h := by cases h
  quadric_power_norm_zero_of_span _ h := by cases h
  quadric_power_norm_interch _ h := by cases h
  nonalg_transfer p _ xs _ ha _ c hc hn hs := p.transfer xs ha c hc hn hs

theorem freeEnds : (model M).FreeEnds := by
  intro N _ a c I p _ _ _
  let r : Chain M (a :: (I ++ [c])) := p
  have hf := r.left 0 (a :: (I ++ [c])).length le_rfl (by simp; omega) le_rfl
  change FreeOver (r.fld 1 1) (r.fld 0 1)
    (r.fld (1+0) (1+(↑(I ++ [c]).length : ℤ)))
  simpa only [List.length_cons, Nat.cast_add,Nat.cast_one,zero_add,add_zero,add_comm] using hf

end Ivrii.Formal.RegularWord
