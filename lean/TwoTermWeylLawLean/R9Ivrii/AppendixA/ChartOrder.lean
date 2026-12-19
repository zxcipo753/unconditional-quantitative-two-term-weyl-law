module

public import TwoTermWeylLawLean.R9Ivrii.AppendixA.BilliardLocal
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Higher-Order Vanishing, Chart Independence, Iterate Order, Similarities, and Measure Zero

Provides:
1. Higher-order composition formulas via `iteratedFDeriv_comp` and `OrderedFinpartition`.
2. Chart independence of `Detected` / `ExactOrder` and equivalence with coordinate displacement.
3. Iterate multiplication: `ExactOrder Ω q z k → ExactOrder Ω (q * j) z k` for `j > 0`, `2 ≤ k`.
4. Euclidean similarity invariance of all billiard predicates.
5. `sectionMeasure Ω (fixed Ω q) = 0` from `Bounds d q N (↑(N + 1))`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace ENNReal

namespace Ivrii.AppendixA

/-! ## 1. Higher-order vanishing and composition via `OrderedFinpartition` -/

/-- All positive derivatives of `f` up through order `k` vanish at `x`. -/
def VanishesThrough {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (k : ℕ) (f : X → Y) (x : X) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0

theorem vanishesThrough_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (x : X) :
    VanishesThrough 0 f x := fun _ h1 h0 => absurd (le_trans h1 h0) (by decide)

theorem vanishesThrough_mono {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k₁ k₂ : ℕ} {f : X → Y} {x : X}
    (h : VanishesThrough k₂ f x) (hle : k₁ ≤ k₂) : VanishesThrough k₁ f x :=
  fun j h1 hj => h j h1 (le_trans hj hle)

theorem eventuallyEq_iteratedFDeriv_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : X → Y} {x : X} (j : ℕ)
    (heq : f =ᶠ[𝓝 x] g) : iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x :=
  (Filter.EventuallyEq.iteratedFDeriv ℝ heq j).self_of_nhds

theorem vanishesThrough_congr {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} {f g : X → Y} {x : X}
    (heq : f =ᶠ[𝓝 x] g) : VanishesThrough k f x ↔ VanishesThrough k g x := by
  constructor <;> intro h j h1 hj
  · rw [← eventuallyEq_iteratedFDeriv_eq j heq]; exact h j h1 hj
  · rw [eventuallyEq_iteratedFDeriv_eq j heq]; exact h j h1 hj

theorem strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) : f = id := by
  have hle : ∀ k : ℕ, ∀ hk : k < n, k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hjn
      have hj : j < n := Nat.lt_of_succ_lt hjn
      have hlt : (f ⟨j, hj⟩).val < (f ⟨j + 1, hjn⟩).val := hf (by show j < j + 1; omega)
      have := ih hj
      omega
  have hge : ∀ d : ℕ, ∀ k : ℕ, ∀ hk : k < n, n - 1 - k = d → (f ⟨k, hk⟩).val ≤ k := by
    intro d
    induction d with
    | zero =>
      intro k hk h0
      have hfl := (f ⟨k, hk⟩).isLt
      omega
    | succ d ih =>
      intro k hk hkd
      have hk1 : k + 1 < n := by omega
      have hlt : (f ⟨k, hk⟩).val < (f ⟨k + 1, hk1⟩).val := hf (by show k < k + 1; omega)
      have := ih (k + 1) hk1 (by omega)
      omega
  ext i
  exact le_antisymm (hge (n - 1 - i.val) i.val i.isLt rfl) (hle i.val i.isLt)

/-- The single-block ordered finpartition of `Fin n` (for `0 < n`). -/
def indiscretePartition {n : ℕ} (hn : 0 < n) : OrderedFinpartition n where
  length := 1
  partSize _ := n
  partSize_pos _ := hn
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint := by intro a _ b _ h; exact absurd (Subsingleton.elim a b) h
  cover x := ⟨⟨0, Nat.zero_lt_one⟩, x, rfl⟩

theorem orderedFinpartition_length_pos {n : ℕ} (hn : 0 < n) (c : OrderedFinpartition n) :
    0 < c.length := by
  rcases c.cover ⟨0, hn⟩ with ⟨m, _⟩
  exact Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ m))

theorem orderedFinpartition_sum_partSize {n : ℕ} (c : OrderedFinpartition n) :
    ∑ m : Fin c.length, c.partSize m = n := by
  have hcard := Fintype.card_congr c.equivSigma
  simpa [Fintype.card_sigma, Fintype.card_fin] using hcard

theorem orderedFinpartition_eq_atomic_of_length_eq {n : ℕ} (c : OrderedFinpartition n)
    (hlen : c.length = n) : c = OrderedFinpartition.atomic n := by
  have hsum : ∑ m : Fin c.length, c.partSize m = n := orderedFinpartition_sum_partSize c
  have hps : ∀ m : Fin c.length, c.partSize m = 1 := by
    intro m
    by_contra hne
    have hge2 : 2 ≤ c.partSize m := by have := c.partSize_pos m; omega
    have hsum_ge : n + 1 ≤ ∑ i : Fin c.length, c.partSize i := by
      have hsplit := Finset.add_sum_erase Finset.univ c.partSize (Finset.mem_univ m)
      have hrest : c.length - 1 ≤ ∑ i ∈ Finset.univ.erase m, c.partSize i := by
        calc c.length - 1 = ∑ _i ∈ Finset.univ.erase m, (1 : ℕ) := by
              simp [Finset.card_erase_of_mem]
          _ ≤ ∑ i ∈ Finset.univ.erase m, c.partSize i :=
              Finset.sum_le_sum fun i _ => c.partSize_pos i
      omega
    omega
  have htop : ∀ m : Fin c.length,
      (c.emb m ⟨c.partSize m - 1, Nat.sub_one_lt_of_lt (c.partSize_pos m)⟩).val = m.val := by
    let g : Fin n → Fin n := fun i =>
      let m : Fin c.length := ⟨i.val, by omega⟩
      c.emb m ⟨c.partSize m - 1, Nat.sub_one_lt_of_lt (c.partSize_pos m)⟩
    have hg : StrictMono g := by
      intro i j hij
      exact c.parts_strictMono (show (⟨i.val, by omega⟩ : Fin c.length) < ⟨j.val, by omega⟩ from hij)
    have hgid := strictMono_fin_eq_id hg
    intro m
    have := congrArg Fin.val (congrFun hgid ⟨m.val, by omega⟩)
    simpa [g] using this
  cases c with
  | mk len ps ps_pos emb emb_sm parts_sm disj cov =>
    dsimp only at hlen hps htop
    subst hlen
    have hps_eq : ps = fun _ => 1 := funext hps
    subst hps_eq
    have hemb_eq : emb = fun m _ => m := by
      funext m i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      subst hi
      exact Fin.ext (htop m)
    subst hemb_eq
    rfl

theorem orderedFinpartition_eq_indiscrete_of_length_eq_one {n : ℕ} (hn : 0 < n)
    (c : OrderedFinpartition n) (hlen : c.length = 1) : c = indiscretePartition hn := by
  have hsum : ∑ m : Fin c.length, c.partSize m = n := orderedFinpartition_sum_partSize c
  have hps : ∀ m : Fin c.length, c.partSize m = n := by
    intro m
    have hm : m = ⟨0, by omega⟩ := by ext; have := m.isLt; omega
    have h1 : ∑ i : Fin c.length, c.partSize i = c.partSize ⟨0, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · intro b _ hb; exfalso; apply hb; ext; have := b.isLt; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hm, ← h1, hsum]
  cases c with
  | mk len ps ps_pos emb emb_sm parts_sm disj cov =>
    dsimp only at hlen hps
    subst hlen
    have hps_eq : ps = fun _ => n := funext hps
    subst hps_eq
    have hemb_eq : emb = fun _ => id := by
      funext m
      exact strictMono_fin_eq_id (emb_sm m)
    subst hemb_eq
    rfl

theorem taylorComp_of_left_vanishes {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q : FormalMultilinearSeries ℝ F G) (p : FormalMultilinearSeries ℝ E F)
    {n : ℕ} (hn : 0 < n) (hq : ∀ j, 1 ≤ j → j < n → q j = 0) :
    ∀ v : Fin n → E, (q.taylorComp p n) v = q n (fun i => p 1 (fun _ => v i)) := by
  intro v
  unfold FormalMultilinearSeries.taylorComp
  rw [sum_apply, Finset.sum_eq_single (OrderedFinpartition.atomic n)]
  · rfl
  · intro c _ hne
    have hlt : c.length < n :=
      lt_of_le_of_ne c.length_le (fun heq => hne (orderedFinpartition_eq_atomic_of_length_eq c heq))
    have hpos : 1 ≤ c.length := orderedFinpartition_length_pos hn c
    simp [FormalMultilinearSeries.compAlongOrderedFinpartition_apply, hq c.length hpos hlt]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem taylorComp_of_mid_vanishes {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q : FormalMultilinearSeries ℝ F G) (p : FormalMultilinearSeries ℝ E F)
    {n : ℕ} (hn : 2 ≤ n) (hp : ∀ j, 2 ≤ j → j < n → p j = 0) :
    ∀ v : Fin n → E,
      (q.taylorComp p n) v =
        q n (fun i => p 1 (fun _ => v i)) + q 1 (fun _ => p n v) := by
  intro v
  have hn0 : 0 < n := by omega
  have hne_ai : OrderedFinpartition.atomic n ≠ indiscretePartition hn0 := by
    intro heq
    have := congrArg OrderedFinpartition.length heq
    simp [OrderedFinpartition.atomic, indiscretePartition] at this
    omega
  unfold FormalMultilinearSeries.taylorComp
  rw [sum_apply]
  have hsub : ({OrderedFinpartition.atomic n, indiscretePartition hn0} :
      Finset (OrderedFinpartition n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne_ai]
    rfl
  · intro c _ hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    have hpos : 0 < c.length := orderedFinpartition_length_pos hn0 c
    have hge2 : 2 ≤ c.length := by
      by_contra hlt
      have h1 : c.length = 1 := by omega
      exact hc.2 (orderedFinpartition_eq_indiscrete_of_length_eq_one hn0 c h1)
    have hlt_n : c.length < n :=
      lt_of_le_of_ne c.length_le (fun heq => hc.1 (orderedFinpartition_eq_atomic_of_length_eq c heq))
    have hex : ∃ m : Fin c.length, 2 ≤ c.partSize m := by
      by_contra hall
      push Not at hall
      have hsum := orderedFinpartition_sum_partSize c
      have hle : ∑ m : Fin c.length, c.partSize m ≤ c.length := by
        calc ∑ m : Fin c.length, c.partSize m
            ≤ ∑ _m : Fin c.length, (1 : ℕ) := Finset.sum_le_sum fun m _ => by have := hall m; omega
          _ = c.length := by simp
      omega
    rcases hex with ⟨m0, hm0⟩
    have hex2 : ∃ m1 : Fin c.length, m1 ≠ m0 := by
      by_cases h0 : (⟨0, hpos⟩ : Fin c.length) = m0
      · exact ⟨⟨1, hge2⟩, fun h => Nat.zero_ne_one (congrArg Fin.val (h0.trans h.symm))⟩
      · exact ⟨⟨0, hpos⟩, h0⟩
    rcases hex2 with ⟨m1, hm1⟩
    have hm0_lt : c.partSize m0 < n := by
      have hsum := orderedFinpartition_sum_partSize c
      have h2 : c.partSize m0 + c.partSize m1 ≤ ∑ m : Fin c.length, c.partSize m := by
        have hpair : ({m0, m1} : Finset (Fin c.length)) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := c.partSize) hpair (fun _ _ _ => Nat.zero_le _)
        rwa [Finset.sum_pair hm1.symm] at this
      have := c.partSize_pos m1
      omega
    have hzero : p (c.partSize m0) = 0 := hp _ hm0 hm0_lt
    simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
    have harg0 : (c.applyOrderedFinpartition (fun m => p (c.partSize m)) v) m0 = 0 := by
      simp [OrderedFinpartition.applyOrderedFinpartition, hzero]
    exact ContinuousMultilinearMap.map_coord_zero _ m0 harg0

theorem iteratedFDeriv_comp_of_left_vanishes {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E} {n : ℕ} (hn : 0 < n)
    (hg : ContDiffAt ℝ n g (f x)) (hf : ContDiffAt ℝ n f x)
    (hvan : VanishesThrough (n - 1) g (f x)) :
    ∀ v : Fin n → E,
      iteratedFDeriv ℝ n (g ∘ f) x v = iteratedFDeriv ℝ n g (f x) (fun i => fderiv ℝ f x (v i)) := by
  intro v
  rw [iteratedFDeriv_comp hg hf le_rfl]
  have htc := taylorComp_of_left_vanishes (ftaylorSeries ℝ g (f x)) (ftaylorSeries ℝ f x) hn
    (fun j h1 hj => hvan j h1 (Nat.le_sub_one_of_lt hj)) v
  rw [htc]
  simp [ftaylorSeries, iteratedFDeriv_one_apply]

theorem vanishesThrough_comp_left {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E} {k : ℕ}
    (hg : ContDiffAt ℝ k g (f x)) (hf : ContDiffAt ℝ k f x)
    (hvan : VanishesThrough k g (f x)) :
    VanishesThrough k (g ∘ f) x := by
  intro j h1 hj
  ext v
  have hle : (j : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hj
  rw [iteratedFDeriv_comp_of_left_vanishes h1 (hg.of_le hle) (hf.of_le hle)
    (vanishesThrough_mono hvan (by omega))]
  rw [hvan j h1 hj]
  simp

theorem iteratedFDeriv_comp_add_sub {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : X → Y} {F : X → X} {x : X} {n : ℕ} (hn : 1 ≤ n)
    (hp : ContDiffAt ℝ n p x) (hF : ContDiffAt ℝ n F x) (hF0 : F x = 0)
    (hvan : VanishesThrough (n - 1) F x) :
    ∀ v : Fin n → X,
      iteratedFDeriv ℝ n (fun y => p (y + F y) - p y) x v =
        fderiv ℝ p x (iteratedFDeriv ℝ n F x v) := by
  intro v
  let ψ : X → X := fun y => y + F y
  have hψ0 : ψ x = x := by simp [ψ, hF0]
  have hψ_cd : ContDiffAt ℝ n ψ x := contDiffAt_id.add hF
  have hpψ_cd : ContDiffAt ℝ n (p ∘ ψ) x := (hψ0.symm ▸ hp).comp x hψ_cd
  have hsub := iteratedFDeriv_sub_apply hpψ_cd hp
  change (iteratedFDeriv ℝ n (p ∘ ψ - p) x) v = _
  rw [hsub, sub_apply]
  rcases eq_or_lt_of_le hn with rfl | hge2
  · have hd_p := (hp.of_le le_rfl).differentiableAt (by simp)
    have hd_F := (hF.of_le le_rfl).differentiableAt (by simp)
    have hfd_ψ : HasFDerivAt ψ (ContinuousLinearMap.id ℝ X + fderiv ℝ F x) x :=
      (hasFDerivAt_id x).fun_add hd_F.hasFDerivAt
    have hfd_p : HasFDerivAt p (fderiv ℝ p x) (ψ x) := by rw [hψ0]; exact hd_p.hasFDerivAt
    have hfd_comp : HasFDerivAt (p ∘ ψ) ((fderiv ℝ p x).comp (ContinuousLinearMap.id ℝ X + fderiv ℝ F x)) x :=
      hfd_p.comp x hfd_ψ
    simp only [iteratedFDeriv_one_apply, hfd_comp.fderiv, ContinuousLinearMap.comp_apply,
      add_apply, ContinuousLinearMap.id_apply, map_add, add_sub_cancel_left]
  · have h1F : iteratedFDeriv ℝ 1 F x = 0 := hvan 1 le_rfl (by omega)
    have hfd_F : fderiv ℝ F x = 0 := by
      ext u
      have := congrFun (congrArg DFunLike.coe h1F) (fun _ => u)
      simpa [iteratedFDeriv_one_apply] using this
    have hd_F := (hF.of_le (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hge2) : (1 : ℕ∞ω) ≤ n)).differentiableAt (by simp)
    have hfd_ψ : fderiv ℝ ψ x = ContinuousLinearMap.id ℝ X := by
      have := ((hasFDerivAt_id x).fun_add hd_F.hasFDerivAt).fderiv
      simpa [ψ, hfd_F] using this
    have hid0_all : ∀ k, 2 ≤ k → iteratedFDeriv ℝ k (id : X → X) x = 0 := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [show m + 2 = (m + 1) + 1 from rfl, iteratedFDeriv_succ_eq_comp_right]
      have hfd_id : fderiv ℝ (id : X → X) = fun _ => ContinuousLinearMap.id ℝ X :=
        funext fun y => (hasFDerivAt_id y).fderiv
      rw [hfd_id, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
      ext v; simp
    have hmid : ∀ j, 2 ≤ j → j < n → ftaylorSeries ℝ ψ x j = 0 := by
      intro j hj2 hjn
      have hle : (j : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hjn.le
      change iteratedFDeriv ℝ j ((id : X → X) + F) x = 0
      rw [iteratedFDeriv_add_apply contDiffAt_id (hF.of_le hle), hid0_all j hj2, zero_add]
      exact hvan j (by omega) (by omega)
    have hDnψ : iteratedFDeriv ℝ n ψ x = iteratedFDeriv ℝ n F x := by
      change iteratedFDeriv ℝ n ((id : X → X) + F) x = _
      rw [iteratedFDeriv_add_apply contDiffAt_id hF, hid0_all n hge2, zero_add]
    rw [iteratedFDeriv_comp (hψ0.symm ▸ hp) hψ_cd le_rfl]
    have htc := taylorComp_of_mid_vanishes (ftaylorSeries ℝ p (ψ x)) (ftaylorSeries ℝ ψ x) hge2 hmid v
    rw [htc]
    simp only [ftaylorSeries, hψ0, iteratedFDeriv_one_apply, hfd_ψ, ContinuousLinearMap.id_apply,
      hDnψ, add_sub_cancel_left]

theorem iteratedFDeriv_iterate_sub_id {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X → X} {x : X} {k : ℕ} (hk : 2 ≤ k)
    (hG : ContDiffAt ℝ k G x) (hfix : G x = x)
    (hvan : VanishesThrough (k - 1) (fun y => G y - y) x) :
    ∀ j : ℕ, ContDiffAt ℝ k G^[j] x ∧ G^[j] x = x ∧
      VanishesThrough (k - 1) (fun y => G^[j] y - y) x ∧
      iteratedFDeriv ℝ k (fun y => G^[j] y - y) x =
        (j : ℝ) • iteratedFDeriv ℝ k (fun y => G y - y) x := by
  have hk1 : (1 : ℕ∞ω) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h1 : iteratedFDeriv ℝ 1 (fun y => G y - y) x = 0 := hvan 1 le_rfl (by omega)
  have hfdG : fderiv ℝ G x = ContinuousLinearMap.id ℝ X := by
    have hfd : fderiv ℝ (fun y => G y - y) x = 0 := by
      ext v
      have := congrFun (congrArg DFunLike.coe h1) (fun _ => v)
      simpa [iteratedFDeriv_one_apply] using this
    have hdG := (hG.of_le hk1).differentiableAt (by simp)
    have hsub : fderiv ℝ (fun y => G y - y) x = fderiv ℝ G x - ContinuousLinearMap.id ℝ X := by
      simpa [fderiv_id] using fderiv_fun_sub hdG differentiableAt_id
    rw [hsub] at hfd
    exact sub_eq_zero.mp hfd
  intro j
  induction j with
  | zero =>
    refine ⟨contDiffAt_id, rfl, ?_, ?_⟩
    · intro m h1m _; simp
    · simp
  | succ m ih =>
    rcases ih with ⟨hGm_cd, hGm_fix, hGm_van, hGm_k⟩
    have hGm1_cd : ContDiffAt ℝ k G^[m + 1] x := by
      rw [Function.iterate_succ]
      exact (hfix.symm ▸ hGm_cd).comp x hG
    have hGm1_fix : G^[m + 1] x = x := by
      rw [Function.iterate_succ_apply, hfix, hGm_fix]
    let H : X → X := fun y => G^[m] y - y
    have hH_cd : ContDiffAt ℝ k H x := hGm_cd.sub contDiffAt_id
    have hR_cd : ContDiffAt ℝ k (fun y => G y - y) x := hG.sub contDiffAt_id
    have hdecomp : (fun y => G^[m + 1] y - y) = (H ∘ G) + (fun y => G y - y) := by
      ext y; simp [H, Function.iterate_succ_apply]
    refine ⟨hGm1_cd, hGm1_fix, ?_, ?_⟩
    · intro l hl1 hlk
      have hle : (l : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast (by omega : l ≤ k)
      rw [hdecomp, iteratedFDeriv_add_apply ((hfix.symm ▸ hH_cd.of_le hle).comp x (hG.of_le hle))
        (hR_cd.of_le hle)]
      have hHG0 : iteratedFDeriv ℝ l (H ∘ G) x = 0 :=
        vanishesThrough_comp_left (hfix.symm ▸ hH_cd.of_le hle) (hG.of_le hle)
          (hfix.symm ▸ vanishesThrough_mono hGm_van hlk) l hl1 le_rfl
      rw [hHG0, hvan l hl1 hlk, add_zero]
    · rw [hdecomp, iteratedFDeriv_add_apply ((hfix.symm ▸ hH_cd).comp x hG) hR_cd]
      have hHG_k : iteratedFDeriv ℝ k (H ∘ G) x = iteratedFDeriv ℝ k H x := by
        ext v
        rw [iteratedFDeriv_comp_of_left_vanishes (by omega) (hfix.symm ▸ hH_cd) hG
          (hfix.symm ▸ hGm_van)]
        simp [hfix, hfdG]
      rw [hHG_k, hGm_k, Nat.cast_succ, add_smul, one_smul]

/-! ## 2. Chart independence of `Detected` / `ExactOrder` and coordinate displacement -/

theorem chart_transition {d : ℕ} {r : ℕ∞ω} {Ω : Set (E d)} {U₁ U₂ : Set (E (2 * d - 2))}
    {p₁ p₂ : E (2 * d - 2) → State d} {x₁ x₂ : E (2 * d - 2)}
    (hC₁ : Chart r Ω U₁ p₁) (hC₂ : Chart r Ω U₂ p₂)
    (hx₁ : x₁ ∈ U₁) (hx₂ : x₂ ∈ U₂) (heq : p₁ x₁ = p₂ x₂) :
    ∃ φ : E (2 * d - 2) → E (2 * d - 2), ∃ ψ : E (2 * d - 2) → E (2 * d - 2),
      ContDiffAt ℝ r φ x₁ ∧ ContDiffAt ℝ r ψ x₂ ∧
      φ x₁ = x₂ ∧ ψ x₂ = x₁ ∧
      (∀ᶠ y in 𝓝 x₁, p₂ (φ y) = p₁ y ∧ ψ (φ y) = y) ∧
      (∀ᶠ y in 𝓝 x₂, p₁ (ψ y) = p₂ y ∧ φ (ψ y) = y) := by
  rcases hC₁ with ⟨⟨hU₁, hp₁, a₁, hL₁, ha₁⟩, V₁, hV₁, hImg₁⟩
  rcases hC₂ with ⟨⟨hU₂, hp₂, a₂, hL₂, ha₂⟩, V₂, hV₂, hImg₂⟩
  rcases ha₁ x₁ hx₁ with ⟨W₁, hW₁, ha₁_cd⟩
  rcases ha₂ x₂ hx₂ with ⟨W₂, hW₂, ha₂_cd⟩
  let φ := a₂ ∘ p₁
  let ψ := a₁ ∘ p₂
  have hp₁_at : ContDiffAt ℝ r p₁ x₁ := hp₁.contDiffAt (hU₁.mem_nhds hx₁)
  have hp₂_at : ContDiffAt ℝ r p₂ x₂ := hp₂.contDiffAt (hU₂.mem_nhds hx₂)
  have hφ_cd : ContDiffAt ℝ r φ x₁ := (heq.symm ▸ ha₂_cd.contDiffAt hW₂).comp x₁ hp₁_at
  have hψ_cd : ContDiffAt ℝ r ψ x₂ := (heq ▸ ha₁_cd.contDiffAt hW₁).comp x₂ hp₂_at
  have hφ0 : φ x₁ = x₂ := by simp [φ, heq, hL₂ hx₂]
  have hψ0 : ψ x₂ = x₁ := by simp [ψ, ← heq, hL₁ hx₁]
  have hmem₁ : p₁ x₁ ∈ sectionSpace Ω ∩ V₂ := by
    rw [heq, ← hImg₂]; exact ⟨x₂, hx₂, rfl⟩
  have hmem₂ : p₂ x₂ ∈ sectionSpace Ω ∩ V₁ := by
    rw [← heq, ← hImg₁]; exact ⟨x₁, hx₁, rfl⟩
  have hev₁ : ∀ᶠ y in 𝓝 x₁, p₂ (φ y) = p₁ y ∧ ψ (φ y) = y := by
    have h1 : ∀ᶠ y in 𝓝 x₁, y ∈ U₁ := hU₁.mem_nhds hx₁
    have h2 : ∀ᶠ y in 𝓝 x₁, p₁ y ∈ V₂ := hp₁_at.continuousAt.eventually (hV₂.mem_nhds hmem₁.2)
    filter_upwards [h1, h2] with y hyU₁ hyV₂
    have hsec : p₁ y ∈ sectionSpace Ω := by
      have : p₁ y ∈ p₁ '' U₁ := ⟨y, hyU₁, rfl⟩
      rw [hImg₁] at this; exact this.1
    have hmem : p₁ y ∈ p₂ '' U₂ := by rw [hImg₂]; exact ⟨hsec, hyV₂⟩
    rcases hmem with ⟨u, huU₂, hpu⟩
    have hφy : φ y = u := by simp [φ, ← hpu, hL₂ huU₂]
    refine ⟨by rw [hφy, hpu], ?_⟩
    simp [ψ, hφy, hpu, hL₁ hyU₁]
  have hev₂ : ∀ᶠ y in 𝓝 x₂, p₁ (ψ y) = p₂ y ∧ φ (ψ y) = y := by
    have h1 : ∀ᶠ y in 𝓝 x₂, y ∈ U₂ := hU₂.mem_nhds hx₂
    have h2 : ∀ᶠ y in 𝓝 x₂, p₂ y ∈ V₁ := hp₂_at.continuousAt.eventually (hV₁.mem_nhds hmem₂.2)
    filter_upwards [h1, h2] with y hyU₂ hyV₁
    have hsec : p₂ y ∈ sectionSpace Ω := by
      have : p₂ y ∈ p₂ '' U₂ := ⟨y, hyU₂, rfl⟩
      rw [hImg₂] at this; exact this.1
    have hmem : p₂ y ∈ p₁ '' U₁ := by rw [hImg₁]; exact ⟨hsec, hyV₁⟩
    rcases hmem with ⟨u, huU₁, hpu⟩
    have hψy : ψ y = u := by simp [ψ, ← hpu, hL₁ huU₁]
    refine ⟨by rw [hψy, hpu], ?_⟩
    simp [φ, hψy, hpu, hL₂ hyU₂]
  exact ⟨φ, ψ, hφ_cd, hψ_cd, hφ0, hψ0, hev₁, hev₂⟩

theorem chart_mono {d : ℕ} {r₁ r₂ : ℕ∞ω} {Ω : Set (E d)} {U : Set (E (2 * d - 2))}
    {p : E (2 * d - 2) → State d} (h : Chart r₁ Ω U p) (hle : r₂ ≤ r₁) : Chart r₂ Ω U p := by
  rcases h with ⟨⟨hU, hp, a, hL, ha⟩, V, hV, hImg⟩
  refine ⟨⟨hU, hp.of_le hle, a, hL, fun x hx => ?_⟩, V, hV, hImg⟩
  rcases ha x hx with ⟨W, hW, hcd⟩
  exact ⟨W, hW, hcd.of_le hle⟩

theorem vanishesThrough_chart_iff {d : ℕ} {Ω : Set (E d)} {q k : ℕ}
    {U₁ U₂ : Set (E (2 * d - 2))} {p₁ p₂ : E (2 * d - 2) → State d} {x₁ x₂ : E (2 * d - 2)}
    (hC₁ : Chart k Ω U₁ p₁) (hC₂ : Chart k Ω U₂ p₂)
    (hx₁ : x₁ ∈ U₁) (hx₂ : x₂ ∈ U₂) (heq : p₁ x₁ = p₂ x₂)
    (hcd₁ : ContDiffAt ℝ k (displacement Ω q ∘ p₁) x₁) :
    ContDiffAt ℝ k (displacement Ω q ∘ p₂) x₂ ∧
      (VanishesThrough k (displacement Ω q ∘ p₁) x₁ ↔
        VanishesThrough k (displacement Ω q ∘ p₂) x₂) := by
  rcases chart_transition hC₁ hC₂ hx₁ hx₂ heq with
    ⟨φ, ψ, hφ_cd, hψ_cd, hφ0, hψ0, hev₁, hev₂⟩
  have hcomp₂ : (displacement Ω q ∘ p₂) =ᶠ[𝓝 x₂] (displacement Ω q ∘ p₁) ∘ ψ :=
    hev₂.mono fun y hy => by simp [Function.comp_apply, hy.1]
  have hcomp₁ : (displacement Ω q ∘ p₁) =ᶠ[𝓝 x₁] (displacement Ω q ∘ p₂) ∘ φ :=
    hev₁.mono fun y hy => by simp [Function.comp_apply, hy.1]
  have hcd₂ : ContDiffAt ℝ k (displacement Ω q ∘ p₂) x₂ :=
    ((hψ0.symm ▸ hcd₁).comp x₂ hψ_cd).congr_of_eventuallyEq hcomp₂
  refine ⟨hcd₂, ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · rw [vanishesThrough_congr hcomp₂]
    exact vanishesThrough_comp_left (hψ0.symm ▸ hcd₁) hψ_cd (hψ0.symm ▸ hv)
  · rw [vanishesThrough_congr hcomp₁]
    exact vanishesThrough_comp_left (hφ0.symm ▸ hcd₂) hφ_cd (hφ0.symm ▸ hv)

theorem not_detected_le_iff_vanishesThrough {d : ℕ} {Ω : Set (E d)} {q k : ℕ} {z : State d}
    {U : Set (E (2 * d - 2))} {p : E (2 * d - 2) → State d} {x : E (2 * d - 2)}
    (hC : Chart k Ω U p) (hx : x ∈ U) (hpx : p x = z)
    (hreg : ∀ᶠ y in 𝓝 x, Regular Ω q (p y))
    (hcd : ContDiffAt ℝ k (displacement Ω q ∘ p) x) :
    (∀ j, j ≤ k → ¬ Detected Ω q z j) ↔ VanishesThrough k (displacement Ω q ∘ p) x := by
  constructor
  · intro hnd j h1 hj
    by_contra hne
    have hle : (j : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hj
    exact hnd j hj ⟨h1, U, p, x, chart_mono hC hle, hx, hpx, hreg, hcd.of_le hle, hne⟩
  · intro hv j hjk ⟨hjpos, U', p', x', hC', hx', hpx', _, _, hne⟩
    have hle : (j : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hjk
    have hv' := (vanishesThrough_chart_iff (chart_mono hC hle) hC' hx hx' (hpx.trans hpx'.symm)
      (hcd.of_le hle)).2.mp (vanishesThrough_mono hv hjk)
    exact hne (hv' j hjpos le_rfl)

theorem exactOrder_iff_in_chart {d : ℕ} {Ω : Set (E d)} {q k : ℕ} {z : State d}
    {U : Set (E (2 * d - 2))} {p : E (2 * d - 2) → State d} {x : E (2 * d - 2)}
    (hk : 0 < k) (hC : Chart k Ω U p) (hx : x ∈ U) (hpx : p x = z)
    (hreg : ∀ᶠ y in 𝓝 x, Regular Ω q (p y))
    (hcd : ContDiffAt ℝ k (displacement Ω q ∘ p) x) :
    ExactOrder Ω q z k ↔
      VanishesThrough (k - 1) (displacement Ω q ∘ p) x ∧
      iteratedFDeriv ℝ k (displacement Ω q ∘ p) x ≠ 0 := by
  constructor
  · rintro ⟨hdet, hleast⟩
    have hnd : ∀ j, j ≤ k - 1 → ¬ Detected Ω q z j := fun j hj hd => by
      have := hleast hd; omega
    have hle : ((k - 1 : ℕ) : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast Nat.sub_le k 1
    have hv : VanishesThrough (k - 1) (displacement Ω q ∘ p) x :=
      (not_detected_le_iff_vanishesThrough (chart_mono hC hle) hx hpx hreg (hcd.of_le hle)).mp hnd
    have hne : iteratedFDeriv ℝ k (displacement Ω q ∘ p) x ≠ 0 := by
      intro hz
      have hvk : VanishesThrough k (displacement Ω q ∘ p) x := fun j h1 hj => by
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact hz
        · exact hv j h1 (by omega)
      exact (not_detected_le_iff_vanishesThrough hC hx hpx hreg hcd).mpr hvk k le_rfl hdet
    exact ⟨hv, hne⟩
  · rintro ⟨hv, hne⟩
    refine ⟨⟨hk, U, p, x, hC, hx, hpx, hreg, hcd, hne⟩, ?_⟩
    intro j hj
    by_contra hlt
    push Not at hlt
    have hle : ((k - 1 : ℕ) : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast Nat.sub_le k 1
    exact (not_detected_le_iff_vanishesThrough (chart_mono hC hle) hx hpx hreg (hcd.of_le hle)).mpr
      hv j (by omega) hj

theorem vanishesThrough_disp_iff_coord {d : ℕ} {r : ℕ∞ω} {Ω : Set (E d)} {q k : ℕ} {z : State d}
    {U : Set (E (2 * d - 2))} {p : E (2 * d - 2) → State d} {a : State d → E (2 * d - 2)}
    {x : E (2 * d - 2)}
    (hΩ : Domain r Ω) (hk1 : (k : ℕ∞ω) + 1 ≤ r) (hz : z ∈ fixed Ω q)
    (hC : Chart k Ω U p) (hL : LeftInvOn a p U)
    (ha_cd : ∃ W ∈ 𝓝 z, ContDiffOn ℝ k a W) (hx : x ∈ U) (hpx : p x = z) :
    let F : E (2 * d - 2) → E (2 * d - 2) := fun y => a ((B Ω)^[q] (p y)) - y
    ContDiffAt ℝ k (displacement Ω q ∘ p) x ∧
    ContDiffAt ℝ k F x ∧
    F x = 0 ∧
    (∀ᶠ y in 𝓝 x, Regular Ω q (p y) ∧ (B Ω)^[q] (p y) = p (y + F y)) ∧
    (∀ m ≤ k, VanishesThrough m (displacement Ω q ∘ p) x ↔ VanishesThrough m F x) ∧
    (1 ≤ k → VanishesThrough (k - 1) F x →
      (iteratedFDeriv ℝ k (displacement Ω q ∘ p) x ≠ 0 ↔ iteratedFDeriv ℝ k F x ≠ 0)) := by
  rcases hC with ⟨⟨hU, hp_cd, _, _, _⟩, V, hV, hImg⟩
  rcases ha_cd with ⟨W, hW, ha_cdOn⟩
  rcases B_iterate_contDiffAt_extension hΩ hk1 hz.1 with ⟨Φ, hΦ_cd, hΦ0, hΦ_ev⟩
  have hp_at : ContDiffAt ℝ k p x := hp_cd.contDiffAt (hU.mem_nhds hx)
  have hΦz : Φ z = z := by rw [hΦ0, hz.2]
  have hΦpx : Φ (p x) = z := by rw [hpx, hΦz]
  have hp_tend : Tendsto p (𝓝 x) (𝓝 z) := by
    have := hp_at.continuousAt.tendsto; rwa [hpx] at this
  have hΦp_tend : Tendsto (Φ ∘ p) (𝓝 x) (𝓝 z) := by
    have := hΦ_cd.continuousAt.tendsto.comp hp_tend; rwa [hΦz] at this
  have hmemV : z ∈ V := by
    have : z ∈ p '' U := ⟨x, hx, hpx⟩
    rw [hImg] at this; exact this.2
  have hev_sec : ∀ᶠ y in 𝓝 x, p y ∈ sectionSpace Ω := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have : p y ∈ p '' U := ⟨y, hy, rfl⟩
    rw [hImg] at this; exact this.1
  have hev_Bq : ∀ᶠ y in 𝓝 x, Regular Ω q (p y) ∧ (B Ω)^[q] (p y) = Φ (p y) ∧
      (B Ω)^[q] (p y) ∈ sectionSpace Ω ∧ Φ (p y) ∈ V := by
    filter_upwards [hev_sec, hp_tend.eventually hΦ_ev, hΦp_tend.eventually (hV.mem_nhds hmemV)] with
      y hsec hB hFV
    rcases hB hsec with ⟨hreg, hBeq, hBs⟩
    exact ⟨hreg, hBeq, hBs, hFV⟩
  let F : E (2 * d - 2) → E (2 * d - 2) := fun y => a ((B Ω)^[q] (p y)) - y
  have hF0 : F x = 0 := by
    change a ((B Ω)^[q] (p x)) - x = 0
    rw [hpx, hz.2, ← hpx, hL hx, sub_self]
  have hev_pF : ∀ᶠ y in 𝓝 x, Regular Ω q (p y) ∧ (B Ω)^[q] (p y) = p (y + F y) := by
    filter_upwards [hev_Bq] with y ⟨hreg, hBeq, hBs, hFV⟩
    refine ⟨hreg, ?_⟩
    have hmem : (B Ω)^[q] (p y) ∈ p '' U := by
      rw [hImg]; exact ⟨hBs, hBeq.symm ▸ hFV⟩
    rcases hmem with ⟨u, huU, hpu⟩
    have hF_eq : y + F y = u := by
      simp [F, ← hpu, hL huU]
    rw [hF_eq, hpu]
  have hdisp_eq : (displacement Ω q ∘ p) =ᶠ[𝓝 x] (fun y => Φ (p y) - p y) :=
    hev_Bq.mono fun y hy => by simp [displacement, Function.comp_apply, hy.2.1]
  have hdisp_cd : ContDiffAt ℝ k (displacement Ω q ∘ p) x :=
    (((hpx.symm ▸ hΦ_cd).comp x hp_at).sub hp_at).congr_of_eventuallyEq hdisp_eq
  have hF_eq : F =ᶠ[𝓝 x] (fun y => a (Φ (p y)) - y) :=
    hev_Bq.mono fun y hy => by simp [F, hy.2.1]
  have hF_cd : ContDiffAt ℝ k F x :=
    (((hΦpx.symm ▸ ha_cdOn.contDiffAt hW).comp x ((hpx.symm ▸ hΦ_cd).comp x hp_at)).sub
      contDiffAt_id).congr_of_eventuallyEq hF_eq
  have hdisp_pF : (displacement Ω q ∘ p) =ᶠ[𝓝 x] (fun y => p (y + F y) - p y) :=
    hev_pF.mono fun y hy => by simp [displacement, Function.comp_apply, hy.2]
  have hDp_inj : ∀ hk1 : 1 ≤ k, Function.Injective (fderiv ℝ p x) := by
    intro hk1_nat
    have hle1 : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk1_nat
    have hda : DifferentiableAt ℝ a (p x) := (hpx.symm ▸ (ha_cdOn.contDiffAt hW).of_le hle1).differentiableAt (by simp)
    have hdp : DifferentiableAt ℝ p x := (hp_at.of_le hle1).differentiableAt (by simp)
    have hcomp_id : a ∘ p =ᶠ[𝓝 x] id := Filter.Eventually.mono (hU.mem_nhds hx) fun y hy => hL hy
    have hfd_id : (fderiv ℝ a (p x)).comp (fderiv ℝ p x) = ContinuousLinearMap.id ℝ (E (2 * d - 2)) := by
      have h1 := (hda.hasFDerivAt.comp x hdp.hasFDerivAt).fderiv
      rw [← h1, Filter.EventuallyEq.fderiv_eq hcomp_id, fderiv_id]
    intro u v huv
    have hthis := congrArg (fderiv ℝ a (p x)) huv
    have hu : fderiv ℝ a (p x) (fderiv ℝ p x u) = u := by
      simpa using congrArg (fun L => L u) hfd_id
    have hv : fderiv ℝ a (p x) (fderiv ℝ p x v) = v := by
      simpa using congrArg (fun L => L v) hfd_id
    rw [← hu, ← hv, hthis]
  have hlead : ∀ m, 1 ≤ m → m ≤ k → VanishesThrough (m - 1) F x →
      ∀ v : Fin m → E (2 * d - 2),
        iteratedFDeriv ℝ m (displacement Ω q ∘ p) x v = fderiv ℝ p x (iteratedFDeriv ℝ m F x v) := by
    intro m hm1 hmk hvF v
    have hle : (m : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hmk
    rw [eventuallyEq_iteratedFDeriv_eq m hdisp_pF]
    exact iteratedFDeriv_comp_add_sub hm1 (hp_at.of_le hle) (hF_cd.of_le hle) hF0 hvF v
  have hvan_iff : ∀ m ≤ k, VanishesThrough m (displacement Ω q ∘ p) x ↔ VanishesThrough m F x := by
    intro m
    induction m with
    | zero => intro _; simp [vanishesThrough_zero]
    | succ m ih =>
      intro hmk
      have hmk' : m ≤ k := by omega
      have hih := ih hmk'
      have hinj := hDp_inj (by omega)
      constructor
      · intro hD
        have hvF : VanishesThrough m F x := hih.mp (vanishesThrough_mono hD (Nat.le_succ m))
        intro j hj1 hjm1
        rcases eq_or_lt_of_le hjm1 with rfl | hlt
        · apply ContinuousMultilinearMap.ext; intro v
          have h0 : iteratedFDeriv ℝ (m + 1) (displacement Ω q ∘ p) x v = 0 := by
            rw [hD (m + 1) (Nat.succ_pos m) le_rfl]; simp
          rw [hlead (m + 1) (Nat.succ_pos m) hmk hvF v] at h0
          exact hinj (by rw [zero_apply, map_zero]; exact h0)
        · exact hvF j hj1 (Nat.le_of_lt_succ hlt)
      · intro hF_van
        have hvD : VanishesThrough m (displacement Ω q ∘ p) x :=
          hih.mpr (vanishesThrough_mono hF_van (Nat.le_succ m))
        intro j hj1 hjm1
        rcases eq_or_lt_of_le hjm1 with rfl | hlt
        · ext v
          rw [hlead (m + 1) (Nat.succ_pos m) hmk (vanishesThrough_mono hF_van (Nat.le_succ m)) v,
            hF_van (m + 1) (Nat.succ_pos m) le_rfl]
          simp
        · exact hvD j hj1 (Nat.le_of_lt_succ hlt)
  refine ⟨hdisp_cd, hF_cd, hF0, hev_pF, hvan_iff, ?_⟩
  intro hk1 hvF
  have hinj := hDp_inj hk1
  constructor <;> intro hne hz
  · apply hne
    ext v
    rw [hlead k hk1 le_rfl hvF v, hz]; simp
  · apply hne
    apply ContinuousMultilinearMap.ext; intro v
    have h0 : iteratedFDeriv ℝ k (displacement Ω q ∘ p) x v = 0 := by rw [hz]; simp
    rw [hlead k hk1 le_rfl hvF v] at h0
    exact hinj (by rw [zero_apply, map_zero]; exact h0)

/-! ## 3. Iterate order theorem: `ExactOrder Ω q z k → ExactOrder Ω (q * j) z k` -/

theorem fixed_mul {d : ℕ} {Ω : Set (E d)} {q j : ℕ} {z : State d}
    (hz : z ∈ fixed Ω q) : z ∈ fixed Ω (q * j) := by
  have hiter : ∀ m : ℕ, (B Ω)^[q * m] z = z := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hz.2, ih]
  refine ⟨⟨hz.1.1, fun i hi => ?_⟩, hiter j⟩
  have hq : 0 < q := by
    by_contra h0
    have : q = 0 := by omega
    subst this; simp at hi
  have hmod : i % q < q := Nat.mod_lt i hq
  have hdiv : i = q * (i / q) + i % q := (Nat.div_add_mod i q).symm
  rw [hdiv, add_comm, Function.iterate_add_apply, hiter (i / q)]
  exact hz.1.2 (i % q) hmod

theorem exactOrder_mul_of_two_le {d : ℕ} (hd : 2 ≤ d) {Ω : Set (E d)} {q k j : ℕ} {z : State d}
    (hΩ : Domain (∞ : ℕ∞ω) Ω) (hz : z ∈ fixed Ω q) (hk : 2 ≤ k) (hj : 0 < j)
    (hex : ExactOrder Ω q z k) : ExactOrder Ω (q * j) z k := by
  have hzj : z ∈ fixed Ω (q * j) := fixed_mul hz
  rcases exists_local_chart hd hΩ (by simp) hz.1.1 with ⟨U, p, x, hC, hx, hpx⟩
  rcases hC with ⟨⟨hU, hp_cd, a, hL, ha_cd⟩, V, hV, hImg⟩
  have hCk : Chart k Ω U p := chart_mono ⟨⟨hU, hp_cd, a, hL, ha_cd⟩, V, hV, hImg⟩ (by simp)
  have ha_k : ∃ W ∈ 𝓝 z, ContDiffOn ℝ k a W := by
    rcases ha_cd x hx with ⟨W, hW, hcd⟩
    exact ⟨W, hpx ▸ hW, hcd.of_le (by simp)⟩
  have hk_inf : (k : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by simp
  have h1 := vanishesThrough_disp_iff_coord hΩ hk_inf hz hCk hL ha_k hx hpx
  have h2 := vanishesThrough_disp_iff_coord hΩ hk_inf hzj hCk hL ha_k hx hpx
  rcases h1 with ⟨hdisp_cd, hF_cd, hF0, hev_pF, hvan_iff, hne_iff⟩
  rcases h2 with ⟨hdispj_cd, _, _, hev_pFj, hvanj_iff, hnej_iff⟩
  let G : E (2 * d - 2) → E (2 * d - 2) := fun y => a ((B Ω)^[q] (p y))
  have hG_cd : ContDiffAt ℝ k G x := by
    have : G = fun y => (a ((B Ω)^[q] (p y)) - y) + y := funext fun y => by simp [G]
    rw [this]; exact hF_cd.add contDiffAt_id
  have hGfix : G x = x := sub_eq_zero.mp hF0
  have hreg_ev : ∀ᶠ y in 𝓝 x, Regular Ω q (p y) := hev_pF.mono fun _ h => h.1
  have hregj_ev : ∀ᶠ y in 𝓝 x, Regular Ω (q * j) (p y) := hev_pFj.mono fun _ h => h.1
  have ⟨hvD, hneD⟩ := (exactOrder_iff_in_chart (by omega) hCk hx hpx hreg_ev hdisp_cd).mp hex
  have hvF : VanishesThrough (k - 1) (fun y => G y - y) x :=
    (hvan_iff (k - 1) (Nat.sub_le k 1)).mp hvD
  have hneF : iteratedFDeriv ℝ k (fun y => G y - y) x ≠ 0 :=
    (hne_iff (by omega) hvF).mp hneD
  have hiter_eq : ∀ m : ℕ, ∀ᶠ y in 𝓝 x, (B Ω)^[q * m] (p y) = p (G^[m] y) ∧ G^[m] y ∈ U := by
    intro m
    induction m with
    | zero =>
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ⟨rfl, hy⟩
    | succ m ih =>
      have hG_tend : Tendsto G (𝓝 x) (𝓝 x) := by
        have := hG_cd.continuousAt.tendsto; rwa [hGfix] at this
      have hev_pG : ∀ᶠ y in 𝓝 x, (B Ω)^[q] (p y) = p (G y) :=
        hev_pF.mono fun y hy => by simpa [G, add_sub_cancel] using hy.2
      filter_upwards [hev_pG, hG_tend.eventually ih] with y hy1 hy2
      rw [Nat.mul_succ, Function.iterate_add_apply, hy1, Function.iterate_succ_apply]
      exact hy2
  have hFj_eq : (fun y => a ((B Ω)^[q * j] (p y)) - y) =ᶠ[𝓝 x] (fun y => G^[j] y - y) := by
    filter_upwards [hiter_eq j] with y ⟨hB, hGU⟩
    simp [hB, hL hGU]
  have ⟨_, _, hGj_van, hGj_k⟩ := iteratedFDeriv_iterate_sub_id hk hG_cd hGfix hvF j
  have hvFj : VanishesThrough (k - 1) (fun y => a ((B Ω)^[q * j] (p y)) - y) x :=
    (vanishesThrough_congr hFj_eq).mpr hGj_van
  have hneFj : iteratedFDeriv ℝ k (fun y => a ((B Ω)^[q * j] (p y)) - y) x ≠ 0 := by
    rw [eventuallyEq_iteratedFDeriv_eq k hFj_eq, hGj_k]
    exact smul_ne_zero (Nat.cast_ne_zero.mpr hj.ne') hneF
  rw [exactOrder_iff_in_chart (by omega) hCk hx hpx hregj_ev hdispj_cd]
  exact ⟨(hvanj_iff (k - 1) (Nat.sub_le k 1)).mpr hvFj, (hnej_iff (by omega) hvFj).mpr hneFj⟩

/-! ## 4. Euclidean similarity invariance -/

structure Similarity (d : ℕ) where
  c : ℝ
  hc : 0 < c
  O : E d ≃ₗᵢ[ℝ] E d
  a : E d

namespace Similarity

variable {d : ℕ}

def mapPt (S : Similarity d) (x : E d) : E d := S.c • S.O x + S.a

def symm (S : Similarity d) : Similarity d where
  c := S.c⁻¹
  hc := inv_pos.mpr S.hc
  O := S.O.symm
  a := -(S.c⁻¹ • S.O.symm S.a)

def mapState (S : Similarity d) (z : State d) : State d :=
  state (S.mapPt (pos z)) (S.O (vel z))

theorem mapPt_symm (S : Similarity d) (x : E d) : S.symm.mapPt (S.mapPt x) = x := by
  simp only [symm, mapPt, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_add,
    smul_smul, inv_mul_cancel₀ S.hc.ne', one_smul, add_neg_cancel_right]

theorem symm_mapPt (S : Similarity d) (x : E d) : S.mapPt (S.symm.mapPt x) = x := by
  simp only [symm, mapPt, map_add, map_smul, map_neg, LinearIsometryEquiv.apply_symm_apply,
    smul_add, smul_neg, smul_smul, mul_inv_cancel₀ S.hc.ne', one_smul, neg_add_cancel_right]

theorem mapState_symm (S : Similarity d) (z : State d) : S.symm.mapState (S.mapState z) = z :=
  state_ext (S.mapPt_symm (pos z)) (S.O.symm_apply_apply (vel z))

theorem symm_mapState (S : Similarity d) (z : State d) : S.mapState (S.symm.mapState z) = z :=
  state_ext (S.symm_mapPt (pos z)) (S.O.apply_symm_apply (vel z))

theorem contDiff_mapPt (S : Similarity d) {r : ℕ∞ω} : ContDiff ℝ r S.mapPt :=
  ((contDiff_const (c := S.c)).smul S.O.toContinuousLinearEquiv.contDiff).add (contDiff_const (c := S.a))

theorem contDiff_mapState (S : Similarity d) {r : ℕ∞ω} : ContDiff ℝ r S.mapState :=
  (stateCLM d).contDiff.comp
    ((S.contDiff_mapPt.comp contDiff_pos).prodMk
      (S.O.toContinuousLinearEquiv.contDiff.comp contDiff_vel))

def homeo (S : Similarity d) : E d ≃ₜ E d where
  toFun := S.mapPt
  invFun := S.symm.mapPt
  left_inv := S.mapPt_symm
  right_inv := S.symm_mapPt
  continuous_toFun := (S.contDiff_mapPt (r := 0)).continuous
  continuous_invFun := (S.symm.contDiff_mapPt (r := 0)).continuous

def stateHomeo (S : Similarity d) : State d ≃ₜ State d where
  toFun := S.mapState
  invFun := S.symm.mapState
  left_inv := S.mapState_symm
  right_inv := S.symm_mapState
  continuous_toFun := (S.contDiff_mapState (r := 0)).continuous
  continuous_invFun := (S.symm.contDiff_mapState (r := 0)).continuous

theorem mapPt_image_frontier (S : Similarity d) (Ω : Set (E d)) :
    frontier (S.mapPt '' Ω) = S.mapPt '' frontier Ω := by
  simpa [homeo] using (S.homeo.image_frontier Ω).symm

theorem defines_image (S : Similarity d) {Ω : Set (E d)} {x : E d} {f : E d → ℝ}
    (hf : Defines Ω x f) (hfd : ContDiffAt ℝ 1 f x) :
    Defines (S.mapPt '' Ω) (S.mapPt x) (fun y => S.c * f (S.symm.mapPt y)) ∧
    gradient (fun y => S.c * f (S.symm.mapPt y)) (S.mapPt x) = S.O (gradient f x) := by
  let g : E d → ℝ := fun y => S.c * f (S.symm.mapPt y)
  have hsymm_fd : HasFDerivAt S.symm.mapPt
      (S.c⁻¹ • (S.O.symm.toContinuousLinearEquiv : E d →L[ℝ] E d)) (S.mapPt x) := by
    have h1 := S.O.symm.toContinuousLinearEquiv.hasFDerivAt (x := S.mapPt x)
    have h2 := h1.const_smul S.c⁻¹
    have h3 := h2.fun_add (hasFDerivAt_const (-(S.c⁻¹ • S.O.symm S.a)) (S.mapPt x))
    rw [add_zero] at h3
    exact h3
  have hf_fd : HasFDerivAt f (InnerProductSpace.toDual ℝ (E d) (gradient f x)) x :=
    (hfd.differentiableAt (by simp)).hasGradientAt.hasFDerivAt
  have hg_fd : HasFDerivAt g (InnerProductSpace.toDual ℝ (E d) (S.O (gradient f x))) (S.mapPt x) := by
    have h1 := ((S.mapPt_symm x).symm ▸ hf_fd).comp (S.mapPt x) hsymm_fd
    have h2 := h1.const_mul S.c
    have hlin : S.c • ((InnerProductSpace.toDual ℝ (E d) (gradient f (S.symm.mapPt (S.mapPt x)))).comp
        (S.c⁻¹ • (S.O.symm.toContinuousLinearEquiv : E d →L[ℝ] E d))) =
        InnerProductSpace.toDual ℝ (E d) (S.O (gradient f x)) := by
      apply ContinuousLinearMap.ext; intro v
      rw [S.mapPt_symm]
      change S.c * ⟪gradient f x, S.c⁻¹ • S.O.symm v⟫ = ⟪S.O (gradient f x), v⟫
      rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ S.hc.ne', one_mul]
      have := S.O.inner_map_map (gradient f x) (S.O.symm v)
      simpa using this.symm
    rw [hlin] at h2
    exact h2
  have hgrad_g : gradient g (S.mapPt x) = S.O (gradient f x) :=
    (hasGradientAt_iff_hasFDerivAt.mpr hg_fd).gradient
  refine ⟨⟨?_, ?_, ?_⟩, hgrad_g⟩
  · simp [S.mapPt_symm, hf.1]
  · rw [hgrad_g, S.O.norm_map, hf.2.1]
  · have htend : Tendsto S.symm.mapPt (𝓝 (S.mapPt x)) (𝓝 x) := by
      have := S.homeo.symm.continuous.tendsto (S.mapPt x)
      simpa [homeo, S.mapPt_symm] using this
    filter_upwards [htend.eventually hf.2.2] with y hy
    have hmem : y ∈ S.mapPt '' Ω ↔ S.symm.mapPt y ∈ Ω := by
      constructor
      · rintro ⟨w, hw, rfl⟩; rwa [S.mapPt_symm]
      · intro h; exact ⟨S.symm.mapPt y, h, S.symm_mapPt y⟩
    rw [hmem, hy]
    exact (mul_pos_iff_of_pos_left S.hc).symm

theorem domain_image (S : Similarity d) {r : ℕ∞ω} {Ω : Set (E d)} (hr : 1 ≤ r) (hΩ : Domain r Ω) :
    Domain r (S.mapPt '' Ω) := by
  refine ⟨S.homeo.isOpen_image.mpr hΩ.1, ?_, hΩ.2.2.1.image _ S.homeo.continuous.continuousOn, ?_⟩
  · rcases hΩ.2.1.subset_closedBall 0 with ⟨R, hR⟩
    refine (Metric.isBounded_closedBall (x := S.a) (r := S.c * R)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [Metric.mem_closedBall, dist_eq_norm, mapPt, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos S.hc, S.O.norm_map]
    exact mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx) S.hc.le
  · intro y hy
    rw [S.mapPt_image_frontier] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rcases hΩ.2.2.2 x hx with ⟨f, hf, U, hU, hcd⟩
    have h1 : ContDiffAt ℝ 1 f x := (hcd.contDiffAt hU).of_le hr
    refine ⟨fun z => S.c * f (S.symm.mapPt z), (S.defines_image hf h1).1,
      S.mapPt '' U, S.homeo.isOpenMap.image_mem_nhds hU, ?_⟩
    have hsub : MapsTo S.symm.mapPt (S.mapPt '' U) U := by
      rintro _ ⟨w, hw, rfl⟩; rwa [S.mapPt_symm]
    exact contDiffOn_const.mul (hcd.comp S.symm.contDiff_mapPt.contDiffOn hsub)

theorem normal_image (S : Similarity d) {r : ℕ∞ω} {Ω : Set (E d)} (hr : 1 ≤ r) (hΩ : Domain r Ω)
    {x : E d} (hx : x ∈ frontier Ω) :
    normal (S.mapPt '' Ω) (S.mapPt x) = S.O (normal Ω x) := by
  rcases hΩ.2.2.2 x hx with ⟨f, hf, U, hU, hcd⟩
  have h1 : ContDiffAt ℝ 1 f x := (hcd.contDiffAt hU).of_le hr
  have ⟨hdef, hgrad⟩ := S.defines_image hf h1
  have hg1 : ContDiffAt ℝ 1 (fun y => S.c * f (S.symm.mapPt y)) (S.mapPt x) :=
    contDiffAt_const.mul (((S.mapPt_symm x).symm ▸ h1).comp (S.mapPt x) S.symm.contDiff_mapPt.contDiffAt)
  rw [defines_normal_eq hdef hg1, hgrad, defines_normal_eq hf h1]

theorem mapState_mem_sectionSpace (S : Similarity d) {r : ℕ∞ω} {Ω : Set (E d)}
    (hr : 1 ≤ r) (hΩ : Domain r Ω) {z : State d} :
    S.mapState z ∈ sectionSpace (S.mapPt '' Ω) ↔ z ∈ sectionSpace Ω := by
  constructor
  · rintro ⟨hfr, hnorm, hin⟩
    have hx : pos z ∈ frontier Ω := by
      change S.mapPt (pos z) ∈ frontier (S.mapPt '' Ω) at hfr
      rw [S.mapPt_image_frontier] at hfr
      rcases hfr with ⟨w, hw, heq⟩
      have : w = pos z := by
        have := congrArg S.symm.mapPt heq
        rwa [S.mapPt_symm, S.mapPt_symm] at this
      rwa [← this]
    refine ⟨hx, ?_, ?_⟩
    · simpa [mapState, S.O.norm_map] using hnorm
    · simp only [mapState, pos_state, vel_state, S.normal_image hr hΩ hx, S.O.inner_map_map] at hin
      exact hin
  · rintro ⟨hx, hnorm, hin⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [S.mapPt_image_frontier]; exact ⟨pos z, hx, rfl⟩
    · simp [mapState, S.O.norm_map, hnorm]
    · simp only [mapState, pos_state, vel_state, S.normal_image hr hΩ hx, S.O.inner_map_map]
      exact hin

theorem ray_mapState (S : Similarity d) (z : State d) (t : ℝ) :
    ray (S.mapState z) (S.c * t) = S.mapPt (ray z t) := by
  simp only [ray, mapState, pos_state, vel_state, mapPt, map_add, map_smul, smul_add, smul_smul]
  abel

theorem flight_mapState (S : Similarity d) (Ω : Set (E d)) (z : State d) :
    flight (S.mapPt '' Ω) (S.mapState z) = S.c * flight Ω z := by
  have hset : hitTimes (S.mapPt '' Ω) (S.mapState z) = (fun t => S.c * t) '' hitTimes Ω z := by
    ext s
    constructor
    · rintro ⟨hs, hfr⟩
      refine ⟨S.c⁻¹ * s, ⟨mul_pos (inv_pos.mpr S.hc) hs, ?_⟩, mul_inv_cancel_left₀ S.hc.ne' s⟩
      have h1 : ray (S.mapState z) s = S.mapPt (ray z (S.c⁻¹ * s)) := by
        rw [← S.ray_mapState, mul_inv_cancel_left₀ S.hc.ne']
      rw [h1, S.mapPt_image_frontier] at hfr
      rcases hfr with ⟨w, hw, heq⟩
      have : w = ray z (S.c⁻¹ * s) := by
        have := congrArg S.symm.mapPt heq
        rwa [S.mapPt_symm, S.mapPt_symm] at this
      rwa [← this]
    · rintro ⟨t, ⟨ht, hfr⟩, rfl⟩
      refine ⟨mul_pos S.hc ht, ?_⟩
      rw [S.ray_mapState, S.mapPt_image_frontier]
      exact ⟨ray z t, hfr, rfl⟩
  simp only [flight, hset]
  exact Real.sInf_smul_of_nonneg S.hc.le (hitTimes Ω z)

theorem transverse_mapState (S : Similarity d) {r : ℕ∞ω} {Ω : Set (E d)}
    (hr : 1 ≤ r) (hΩ : Domain r Ω) {z : State d} :
    Transverse (S.mapPt '' Ω) (S.mapState z) ↔ Transverse Ω z := by
  have himp : impact (S.mapPt '' Ω) (S.mapState z) = S.mapPt (impact Ω z) := by
    simp only [impact, S.flight_mapState, S.ray_mapState]
  constructor
  · rintro ⟨⟨hfl, hopen⟩, hin⟩
    have hfl_pos : 0 < flight Ω z := by
      have := hfl.1; rw [S.flight_mapState] at this
      exact (mul_pos_iff_of_pos_left S.hc).mp this
    have himp_fr : impact Ω z ∈ frontier Ω := by
      have h1 : impact (S.mapPt '' Ω) (S.mapState z) ∈ frontier (S.mapPt '' Ω) := hfl.2
      rw [himp, S.mapPt_image_frontier] at h1
      rcases h1 with ⟨w, hw, heq⟩
      have : w = impact Ω z := by
        have := congrArg S.symm.mapPt heq; rwa [S.mapPt_symm, S.mapPt_symm] at this
      rwa [← this]
    refine ⟨⟨⟨hfl_pos, himp_fr⟩, fun t ht => ?_⟩, ?_⟩
    · have hct : S.c * t ∈ Ioo 0 (flight (S.mapPt '' Ω) (S.mapState z)) := by
        rw [S.flight_mapState]; exact ⟨mul_pos S.hc ht.1, mul_lt_mul_of_pos_left ht.2 S.hc⟩
      have hmem := hopen (S.c * t) hct
      rw [S.ray_mapState] at hmem
      rcases hmem with ⟨w, hw, heq⟩
      have : w = ray z t := by
        have := congrArg S.symm.mapPt heq; rwa [S.mapPt_symm, S.mapPt_symm] at this
      rwa [← this]
    · rw [himp, S.normal_image hr hΩ himp_fr] at hin
      simpa [mapState, S.O.inner_map_map] using hin
  · rintro ⟨⟨hfl, hopen⟩, hin⟩
    have himp_fr : impact Ω z ∈ frontier Ω := hfl.2
    refine ⟨⟨⟨by rw [S.flight_mapState]; exact mul_pos S.hc hfl.1,
      by change impact (S.mapPt '' Ω) (S.mapState z) ∈ frontier (S.mapPt '' Ω)
         rw [himp, S.mapPt_image_frontier]; exact ⟨impact Ω z, himp_fr, rfl⟩⟩,
      fun s hs => ?_⟩, ?_⟩
    · have ht : S.c⁻¹ * s ∈ Ioo 0 (flight Ω z) := by
        rw [S.flight_mapState] at hs
        exact ⟨mul_pos (inv_pos.mpr S.hc) hs.1, by
          calc S.c⁻¹ * s < S.c⁻¹ * (S.c * flight Ω z) := mul_lt_mul_of_pos_left hs.2 (inv_pos.mpr S.hc)
            _ = flight Ω z := inv_mul_cancel_left₀ S.hc.ne' _⟩
      have h1 : ray (S.mapState z) s = S.mapPt (ray z (S.c⁻¹ * s)) := by
        rw [← S.ray_mapState, mul_inv_cancel_left₀ S.hc.ne']
      rw [h1]
      exact ⟨ray z (S.c⁻¹ * s), hopen _ ht, rfl⟩
    · rw [himp, S.normal_image hr hΩ himp_fr]
      simpa [mapState, S.O.inner_map_map] using hin

theorem B_mapState (S : Similarity d) {r : ℕ∞ω} {Ω : Set (E d)}
    (hr : 1 ≤ r) (hΩ : Domain r Ω) {z : State d} (hfr : impact Ω z ∈ frontier Ω) :
    B (S.mapPt '' Ω) (S.mapState z) = S.mapState (B Ω z) := by
  have himp : impact (S.mapPt '' Ω) (S.mapState z) = S.mapPt (impact Ω z) := by
    simp only [impact, S.flight_mapState, S.ray_mapState]
  apply state_ext
  · simp only [B, mapState, pos_state]; exact himp
  · change reflect (normal (S.mapPt '' Ω) (impact (S.mapPt '' Ω) (S.mapState z))) (S.O (vel z)) =
      S.O (reflect (normal Ω (impact Ω z)) (vel z))
    rw [himp, S.normal_image hr hΩ hfr]
    simp only [reflect, S.O.inner_map_map, map_sub, map_smul]

theorem B_iterate_mapState (S : Similarity d) {r : ℕ∞ω} {Ω : Set (E d)}
    (hr : 1 ≤ r) (hΩ : Domain r Ω) {q : ℕ} {z : State d} (hreg : Regular Ω q z) :
    (B (S.mapPt '' Ω))^[q] (S.mapState z) = S.mapState ((B Ω)^[q] z) ∧
    Regular (S.mapPt '' Ω) q (S.mapState z) := by
  induction q generalizing z with
  | zero =>
    exact ⟨rfl, (S.mapState_mem_sectionSpace hr hΩ).mpr hreg.1, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    have htr0 : Transverse Ω z := by simpa using hreg.2 0 (Nat.zero_lt_succ k)
    have hB0 : B (S.mapPt '' Ω) (S.mapState z) = S.mapState (B Ω z) :=
      S.B_mapState hr hΩ htr0.1.1.2
    have hreg1 : Regular Ω k (B Ω z) := by
      refine ⟨B_mem_sectionSpace hΩ hr hreg.1 htr0, fun i hi => ?_⟩
      have := hreg.2 (i + 1) (Nat.succ_lt_succ hi)
      rwa [Function.iterate_succ_apply] at this
    rcases ih hreg1 with ⟨hiter, hregk⟩
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · rw [Function.iterate_succ_apply, hB0, hiter, Function.iterate_succ_apply]
    · exact (S.mapState_mem_sectionSpace hr hΩ).mpr hreg.1
    · cases i with
      | zero => simpa using (S.transverse_mapState hr hΩ).mpr htr0
      | succ j =>
        rw [Function.iterate_succ_apply, hB0]
        exact hregk.2 j (Nat.lt_of_succ_lt_succ hi)

theorem fixed_mapState (S : Similarity d) {r : ℕ∞ω} {Ω : Set (E d)}
    (hr : 1 ≤ r) (hΩ : Domain r Ω) {q : ℕ} {z : State d} :
    S.mapState z ∈ fixed (S.mapPt '' Ω) q ↔ z ∈ fixed Ω q := by
  constructor
  · intro hz'
    have hΩ' : Domain r (S.mapPt '' Ω) := S.domain_image hr hΩ
    have hinv_img : S.symm.mapPt '' (S.mapPt '' Ω) = Ω := by
      ext y; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [S.mapPt_symm]
      · intro hy; exact ⟨S.mapPt y, ⟨y, hy, rfl⟩, S.mapPt_symm y⟩
    have ⟨hiter, hreg⟩ := S.symm.B_iterate_mapState hr hΩ' hz'.1
    rw [hinv_img, S.mapState_symm] at hiter hreg
    refine ⟨hreg, ?_⟩
    have := congrArg S.symm.mapState hz'.2
    rw [S.mapState_symm, ← hiter] at this
    exact this
  · intro hz
    have ⟨hiter, hreg⟩ := S.B_iterate_mapState hr hΩ hz.1
    exact ⟨hreg, by rw [hiter, hz.2]⟩

theorem detected_mapState (S : Similarity d) {r : ℕ∞ω} {Ω : Set (E d)}
    (hr : 1 ≤ r) (hΩ : Domain r Ω) {q k : ℕ} {z : State d} :
    Detected (S.mapPt '' Ω) q (S.mapState z) k ↔ Detected Ω q z k := by
  suffices hfwd : ∀ (S : Similarity d) (Ω : Set (E d)), Domain r Ω → ∀ z,
      Detected Ω q z k → Detected (S.mapPt '' Ω) q (S.mapState z) k by
    refine ⟨fun h => ?_, hfwd S Ω hΩ z⟩
    have hinv_img : S.symm.mapPt '' (S.mapPt '' Ω) = Ω := by
      ext y; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [S.mapPt_symm]
      · intro hy; exact ⟨S.mapPt y, ⟨y, hy, rfl⟩, S.mapPt_symm y⟩
    have h1 := hfwd S.symm (S.mapPt '' Ω) (S.domain_image hr hΩ) (S.mapState z) h
    rwa [hinv_img, S.mapState_symm] at h1
  intro S Ω hΩ z ⟨hk, U, p, x, ⟨⟨hU, hp_cd, a, hL, ha_cd⟩, V, hV, hImg⟩, hx, hpx, hreg, hdisp_cd, hne⟩
  let L : State d ≃L[ℝ] State d :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun w => state (S.c • S.O (pos w)) (S.O (vel w))
        invFun := fun w => state (S.c⁻¹ • S.O.symm (pos w)) (S.O.symm (vel w))
        left_inv := fun w => state_ext (by simp [smul_smul, inv_mul_cancel₀ S.hc.ne']) (by simp)
        right_inv := fun w => state_ext (by simp [smul_smul, mul_inv_cancel₀ S.hc.ne']) (by simp)
        map_add' := fun u v => state_ext
          (by change S.c • S.O (posCLM d (u + v)) = S.c • S.O (pos u) + S.c • S.O (pos v)
              rw [map_add, map_add, smul_add]; rfl)
          (by change S.O (velCLM d (u + v)) = S.O (vel u) + S.O (vel v)
              rw [map_add, map_add]; rfl)
        map_smul' := fun t u => state_ext
          (by change S.c • S.O (posCLM d (t • u)) = t • (S.c • S.O (pos u))
              rw [map_smul, map_smul, smul_comm]; rfl)
          (by change S.O (velCLM d (t • u)) = t • S.O (vel u)
              rw [map_smul, map_smul]; rfl) }
  have hdisp_eq : (displacement (S.mapPt '' Ω) q ∘ (S.mapState ∘ p)) =ᶠ[𝓝 x]
      L ∘ (displacement Ω q ∘ p) := by
    filter_upwards [hreg] with y hy
    have hB := (S.B_iterate_mapState hr hΩ hy).1
    apply state_ext
    · simp only [displacement, Function.comp_apply]
      rw [hB]
      change posCLM d (S.mapState ((B Ω)^[q] (p y)) - S.mapState (p y)) =
        S.c • S.O (posCLM d ((B Ω)^[q] (p y) - p y))
      rw [map_sub, map_sub, map_sub, smul_sub]
      change S.mapPt (pos ((B Ω)^[q] (p y))) - S.mapPt (pos (p y)) =
        S.c • S.O (pos ((B Ω)^[q] (p y))) - S.c • S.O (pos (p y))
      simp only [mapPt]
      abel
    · simp only [displacement, Function.comp_apply]
      rw [hB]
      change velCLM d (S.mapState ((B Ω)^[q] (p y)) - S.mapState (p y)) =
        S.O (velCLM d ((B Ω)^[q] (p y) - p y))
      rw [map_sub, map_sub, map_sub]
      rfl
  refine ⟨hk, U, S.mapState ∘ p, x, ?_, hx, by simp [hpx], ?_, ?_, ?_⟩
  · refine ⟨⟨hU, S.contDiff_mapState.comp_contDiffOn hp_cd, a ∘ S.symm.mapState,
      fun y hy => by simp [S.mapState_symm, hL hy], fun y hy => ?_⟩,
      S.mapState '' V, S.stateHomeo.isOpen_image.mpr hV, ?_⟩
    · rcases ha_cd y hy with ⟨W, hW, hcd⟩
      refine ⟨S.mapState '' W, S.stateHomeo.isOpenMap.image_mem_nhds hW, ?_⟩
      exact hcd.comp S.symm.contDiff_mapState.contDiffOn (by rintro _ ⟨w, hw, rfl⟩; rwa [S.mapState_symm])
    · ext w
      constructor
      · rintro ⟨y, hyU, rfl⟩
        have h1 : p y ∈ sectionSpace Ω ∩ V := by rw [← hImg]; exact ⟨y, hyU, rfl⟩
        exact ⟨(S.mapState_mem_sectionSpace hr hΩ).mpr h1.1, p y, h1.2, rfl⟩
      · rintro ⟨hsec, u, huV, rfl⟩
        have h1 : u ∈ p '' U := by
          rw [hImg]; exact ⟨(S.mapState_mem_sectionSpace hr hΩ).mp hsec, huV⟩
        rcases h1 with ⟨y, hyU, rfl⟩
        exact ⟨y, hyU, rfl⟩
  · filter_upwards [hreg] with y hy
    exact (S.B_iterate_mapState hr hΩ hy).2
  · exact (L.toContinuousLinearMap.contDiff.contDiffAt.comp x hdisp_cd).congr_of_eventuallyEq hdisp_eq
  · rw [eventuallyEq_iteratedFDeriv_eq k hdisp_eq, L.iteratedFDeriv_comp_left]
    intro hzero
    apply hne
    ext v
    have := congrFun (congrArg DFunLike.coe hzero) v
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      zero_apply] at this
    exact L.injective (by simpa using this)

theorem exactOrder_mapState (S : Similarity d) {r : ℕ∞ω} {Ω : Set (E d)}
    (hr : 1 ≤ r) (hΩ : Domain r Ω) {q k : ℕ} {z : State d} :
    ExactOrder (S.mapPt '' Ω) q (S.mapState z) k ↔ ExactOrder Ω q z k := by
  have hset : {j | Detected (S.mapPt '' Ω) q (S.mapState z) j} = {j | Detected Ω q z j} := by
    ext j; exact S.detected_mapState hr hΩ
  simp only [ExactOrder, hset]

end Similarity

/-! ## 5. Measure-zero theorem from `Bounds d q N (↑(N + 1))` -/

theorem volume_zero_set_of_partial_pos_convex {m : ℕ} {B : Set (E m)} {g : E m → ℝ} {i : Fin m}
    (hB : IsOpen B) (hconv : Convex ℝ B) (hg : ContDiffOn ℝ 1 g B)
    (hpos : ∀ x ∈ B, 0 < fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) :
    volume {x ∈ B | g x = 0} = 0 := by
  let e : (Fin m → ℝ) ≃ᵐ (ℝ × ({j : Fin m // j ≠ i} → ℝ)) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => ℝ) (fun j => j = i)).trans
      ((MeasurableEquiv.piUnique (fun _ : {j : Fin m // j = i} => ℝ)).prodCongr
        (MeasurableEquiv.refl _))
  have hmp1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  have hmp2 : MeasurePreserving e volume volume := by
    have h1 : MeasurePreserving
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => ℝ) (fun j => j = i))
        volume volume := by
      convert MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin m => ℝ) (fun j => j = i)
    have h2 : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : {j : Fin m // j = i} => ℝ)) volume volume :=
      MeasureTheory.volume_preserving_piUnique (fun _ : {j : Fin m // j = i} => ℝ)
    exact (h2.prod (MeasurePreserving.id volume)).comp h1
  let Φ : E m ≃ᵐ (ℝ × ({j : Fin m // j ≠ i} → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.trans e
  have hmp : MeasurePreserving Φ volume volume := hmp2.comp hmp1
  let Z : Set (E m) := {x ∈ B | g x = 0}
  have hZ_meas : MeasurableSet Z := by
    have hopen_ne : IsOpen {x ∈ B | g x ≠ 0} := by
      rw [isOpen_iff_mem_nhds]
      intro x ⟨hxB, hxne⟩
      have hcont : ContinuousAt g x := (hg.contDiffAt (hB.mem_nhds hxB)).continuousAt
      filter_upwards [hB.mem_nhds hxB, hcont.eventually_ne hxne] with y hyB hyne
      exact ⟨hyB, hyne⟩
    have hdiff : Z = B \ {x ∈ B | g x ≠ 0} := by
      ext x; simp [Z]
    rw [hdiff]
    exact hB.measurableSet.diff hopen_ne.measurableSet
  let S : Set (ℝ × ({j : Fin m // j ≠ i} → ℝ)) := Φ '' Z
  have hS_meas : MeasurableSet S := Φ.measurableSet_image.mpr hZ_meas
  have hvol_eq : volume Z = volume S := by
    rw [← hmp.measure_preimage hS_meas.nullMeasurableSet]
    congr 1; exact (Φ.preimage_image Z).symm
  rw [hvol_eq]
  have hprod : (volume : Measure (ℝ × ({j : Fin m // j ≠ i} → ℝ))) =
      volume.prod volume := rfl
  rw [hprod, Measure.prod_apply_symm hS_meas]
  have hslice_zero : ∀ y : {j : Fin m // j ≠ i} → ℝ,
      volume ((fun t => (t, y)) ⁻¹' S) = 0 := by
    intro y
    suffices hsub : ((fun t => (t, y)) ⁻¹' S).Subsingleton by
      exact hsub.countable.measure_zero volume
    intro t₁ ht₁ t₂ ht₂
    have hm1 : Φ.symm (t₁, y) ∈ Z := by
      have : (t₁, y) ∈ Φ '' Z := ht₁
      rcases this with ⟨z, hz, heq⟩
      rwa [← heq, Φ.symm_apply_apply]
    have hm2 : Φ.symm (t₂, y) ∈ Z := by
      have : (t₂, y) ∈ Φ '' Z := ht₂
      rcases this with ⟨z, hz, heq⟩
      rwa [← heq, Φ.symm_apply_apply]
    let x0 : E m := Φ.symm (0, y)
    have hline_eq : ∀ t : ℝ, Φ.symm (t, y) = x0 + t • EuclideanSpace.single i (1 : ℝ) := by
      intro t
      ext j
      change (e.symm (t, y)) j = (e.symm (0, y)) j + t * (EuclideanSpace.single i (1 : ℝ)).ofLp j
      have he_symm_eq : ∀ s : ℝ, e.symm (s, y) = fun k => if h : k = i then s else y ⟨k, h⟩ := by
        intro s
        apply e.injective
        rw [e.apply_symm_apply]
        apply Prod.ext
        · change s = if h : (default : {k : Fin m // k = i}).1 = i then s else _
          simp [(default : {k : Fin m // k = i}).2]
        · ext ⟨k, hk⟩
          change y ⟨k, hk⟩ = if h : k = i then s else y ⟨k, h⟩
          simp [hk]
      have he_symm : ∀ s : ℝ, (e.symm (s, y)) j = if h : j = i then s else y ⟨j, h⟩ := fun s =>
        congrFun (he_symm_eq s) j
      rw [he_symm t, he_symm 0, PiLp.single_apply]
      split_ifs <;> simp
    let I : Set ℝ := {t : ℝ | Φ.symm (t, y) ∈ B}
    have hI_conv : Convex ℝ I := by
      intro a ha b hb u v hu hv huv
      show Φ.symm (u * a + v * b, y) ∈ B
      have heq : Φ.symm (u * a + v * b, y) = u • Φ.symm (a, y) + v • Φ.symm (b, y) := by
        rw [hline_eq, hline_eq, hline_eq, smul_add, smul_add, smul_smul, smul_smul]
        calc x0 + (u * a + v * b) • EuclideanSpace.single i (1 : ℝ)
            = (u + v) • x0 + (u * a + v * b) • EuclideanSpace.single i (1 : ℝ) := by rw [huv, one_smul]
          _ = (u • x0 + (u * a) • EuclideanSpace.single i (1 : ℝ)) +
              (v • x0 + (v * b) • EuclideanSpace.single i (1 : ℝ)) := by rw [add_smul, add_smul]; abel
      rw [heq]
      exact hconv ha hb hu hv huv
    have hmono : StrictMonoOn (fun t : ℝ => g (Φ.symm (t, y))) I := by
      apply strictMonoOn_of_deriv_pos hI_conv
      · intro t ht
        have hcont : ContinuousAt (fun s : ℝ => Φ.symm (s, y)) t := by
          have : (fun s : ℝ => Φ.symm (s, y)) = fun s => x0 + s • EuclideanSpace.single i (1 : ℝ) :=
            funext hline_eq
          rw [this]; exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        exact (ContinuousAt.comp (f := fun s : ℝ => Φ.symm (s, y)) (hg.contDiffAt (hB.mem_nhds ht)).continuousAt hcont).continuousWithinAt
      · intro t ht
        have htI : t ∈ I := interior_subset ht
        have hline_deriv : HasDerivAt (fun s : ℝ => Φ.symm (s, y)) (EuclideanSpace.single i (1 : ℝ)) t := by
          have : (fun s : ℝ => Φ.symm (s, y)) = fun s => x0 + s • EuclideanSpace.single i (1 : ℝ) :=
            funext hline_eq
          rw [this]
          have h1 := (hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))
          rw [one_smul] at h1
          exact h1.const_add x0
        have hdiff := (hg.contDiffAt (hB.mem_nhds htI)).differentiableAt (by simp)
        have hd := hdiff.hasFDerivAt.comp_hasDerivAt t hline_deriv
        change 0 < deriv (g ∘ fun s : ℝ => Φ.symm (s, y)) t
        rw [hd.deriv]
        exact hpos _ htI
    exact hmono.injOn hm1.1 hm2.1 (hm1.2.trans hm2.2.symm)
  simp [hslice_zero]

theorem euclidean_sum_single {m : ℕ} (v : E m) :
    v = ∑ i : Fin m, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  have hsum : ∀ (s : Finset (Fin m)) (f : Fin m → E m),
      (∑ i ∈ s, f i).ofLp j = ∑ i ∈ s, (f i).ofLp j := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((f a).ofLp j + ·) ih
  rw [hsum]
  simp [PiLp.single_apply]

theorem volume_zero_set_of_iteratedFDeriv_ne_zero {m : ℕ} :
    ∀ k : ℕ, 1 ≤ k → ∀ (U : Set (E m)) (g : E m → ℝ),
      IsOpen U → ContDiffOn ℝ k g U →
      volume {x ∈ U | g x = 0 ∧ iteratedFDeriv ℝ k g x ≠ 0} = 0 := by
  have hbase : ∀ (U : Set (E m)) (g : E m → ℝ),
      IsOpen U → ContDiffOn ℝ 1 g U →
      volume {x ∈ U | g x = 0 ∧ iteratedFDeriv ℝ 1 g x ≠ 0} = 0 := by
    intro U g hU hg
    let Z := {x ∈ U | g x = 0 ∧ iteratedFDeriv ℝ 1 g x ≠ 0}
    have hloc : ∀ x ∈ Z, ∃ B : Set (E m), IsOpen B ∧ x ∈ B ∧ volume (Z ∩ B) = 0 := by
      intro x ⟨hxU, _, hne⟩
      have hfd_ne : fderiv ℝ g x ≠ 0 := by
        intro h0; apply hne; ext v; simp [iteratedFDeriv_one_apply, h0]
      have hex_i : ∃ i : Fin m, fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hfd_ne
        ext v
        rw [euclidean_sum_single v, map_sum]
        simp [map_smul, hall]
      rcases hex_i with ⟨i, hi⟩
      have hfd_cont : ContinuousAt (fun y => fderiv ℝ g y (EuclideanSpace.single i (1 : ℝ))) x := by
        have h1 : ContDiffAt ℝ 0 (fderiv ℝ g) x :=
          (hg.contDiffAt (hU.mem_nhds hxU)).fderiv_right (by simp)
        exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.continuousAt).comp h1.continuousAt
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hev : ∀ᶠ y in 𝓝 x, y ∈ U ∧ fderiv ℝ g y (EuclideanSpace.single i (1 : ℝ)) < 0 :=
          Filter.Eventually.and (hU.mem_nhds hxU) (hfd_cont.eventually (Iio_mem_nhds hlt))
        rw [Metric.eventually_nhds_iff] at hev
        rcases hev with ⟨ρ, hρ, hball⟩
        refine ⟨Metric.ball x ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ, ?_⟩
        apply measure_mono_null (t := {y ∈ Metric.ball x ρ | (-g) y = 0})
        · intro y ⟨hyZ, hyB⟩; exact ⟨hyB, by simp [hyZ.2.1]⟩
        · apply volume_zero_set_of_partial_pos_convex Metric.isOpen_ball (convex_ball x ρ)
            (hg.neg.mono fun y hy => (hball hy).1)
          intro y hy
          have hneg : fderiv ℝ (fun z => -g z) y = -(fderiv ℝ g y) := fderiv_fun_neg
          change 0 < (fderiv ℝ (fun z => -g z) y) (EuclideanSpace.single i (1 : ℝ))
          rw [hneg, neg_apply]
          linarith [(hball hy).2]
      · have hev : ∀ᶠ y in 𝓝 x, y ∈ U ∧ 0 < fderiv ℝ g y (EuclideanSpace.single i (1 : ℝ)) :=
          Filter.Eventually.and (hU.mem_nhds hxU) (hfd_cont.eventually (Ioi_mem_nhds hgt))
        rw [Metric.eventually_nhds_iff] at hev
        rcases hev with ⟨ρ, hρ, hball⟩
        refine ⟨Metric.ball x ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ, ?_⟩
        apply measure_mono_null (t := {y ∈ Metric.ball x ρ | g y = 0})
        · intro y ⟨hyZ, hyB⟩; exact ⟨hyB, hyZ.2.1⟩
        · exact volume_zero_set_of_partial_pos_convex Metric.isOpen_ball (convex_ball x ρ)
            (hg.mono fun y hy => (hball hy).1) (fun y hy => (hball hy).2)
    choose B hB_open hxB hB_vol using fun x : Z => hloc x.1 x.2
    obtain ⟨t, ht_count, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable B hB_open
    have hZ_sub : Z ⊆ ⋃ x ∈ t, (Z ∩ B x) := by
      intro z hz
      have hmem : z ∈ ⋃ x : Z, B x := mem_iUnion.mpr ⟨⟨z, hz⟩, hxB ⟨z, hz⟩⟩
      rw [← ht_cov] at hmem
      rcases mem_iUnion₂.mp hmem with ⟨x, hxt, hzB⟩
      exact mem_iUnion₂.mpr ⟨x, hxt, hz, hzB⟩
    exact measure_mono_null hZ_sub ((measure_biUnion_null_iff ht_count).mpr fun x _ => hB_vol x)
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ih =>
    intro _ U g hU hg
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · exact hbase U g hU hg
    · let h : Fin m → E m → ℝ := fun i y => fderiv ℝ g y (EuclideanSpace.single i (1 : ℝ))
      have hh_cd : ∀ i : Fin m, ContDiffOn ℝ k (h i) U := by
        intro i
        have hfd_cd : ContDiffOn ℝ k (fderiv ℝ g) U := fun y hy =>
          ((hg.contDiffAt (hU.mem_nhds hy)).fderiv_right (by simp)).contDiffWithinAt
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn hfd_cd
      have hsub : {x ∈ U | g x = 0 ∧ iteratedFDeriv ℝ (k + 1) g x ≠ 0} ⊆
          {x ∈ U | g x = 0 ∧ iteratedFDeriv ℝ 1 g x ≠ 0} ∪
          ⋃ i : Fin m, {x ∈ U | h i x = 0 ∧ iteratedFDeriv ℝ k (h i) x ≠ 0} := by
        intro x ⟨hxU, hgx, hne⟩
        by_cases h1 : iteratedFDeriv ℝ 1 g x ≠ 0
        · exact Or.inl ⟨hxU, hgx, h1⟩
        · push Not at h1
          right
          have hfd0 : fderiv ℝ g x = 0 := by
            ext v; have := congrFun (congrArg DFunLike.coe h1) (fun _ => v)
            simpa [iteratedFDeriv_one_apply] using this
          have hex_i : ∃ i : Fin m, iteratedFDeriv ℝ k (h i) x ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hne
            ext v
            rw [iteratedFDeriv_succ_eq_comp_right]
            change ((iteratedFDeriv ℝ k (fderiv ℝ g) x) (Fin.init v)) (v (Fin.last k)) = 0
            rw [euclidean_sum_single (v (Fin.last k)), map_sum]
            apply Finset.sum_eq_zero
            intro i _
            rw [map_smul]
            have hev_eq : (iteratedFDeriv ℝ k (fderiv ℝ g) x (Fin.init v)) (EuclideanSpace.single i (1 : ℝ)) =
                iteratedFDeriv ℝ k (h i) x (Fin.init v) := by
              have hL := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).iteratedFDeriv_comp_left
                ((hg.contDiffAt (hU.mem_nhds hxU)).fderiv_right (m := (k : ℕ∞ω)) (by norm_cast)) le_rfl
              exact (congrFun (congrArg DFunLike.coe hL) (Fin.init v)).symm
            rw [hev_eq, hall i]
            simp
          rcases hex_i with ⟨i, hi⟩
          exact mem_iUnion.mpr ⟨i, hxU, by simp [h, hfd0], hi⟩
      apply measure_mono_null hsub
      apply measure_union_null
      · exact hbase U g hU (hg.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1)))
      · exact measure_iUnion_null fun i => ih hkpos U (h i) hU (hh_cd i)

theorem hausdorffMeasure_eq_zero_of_volume_eq_zero {m : ℕ} {S : Set (E m)} (hS : volume S = 0) :
    (μH[(m : ℝ)] : Measure (E m)) S = 0 := by
  let e : (Fin m → ℝ) ≃L[ℝ] E m := (EuclideanSpace.equiv (Fin m) ℝ).symm
  let T : Set (Fin m → ℝ) := (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm '' S
  have hvolT : volume T = 0 := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
    have hsub : T ⊆ (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm '' toMeasurable volume S :=
      image_mono (subset_toMeasurable volume S)
    have hmeas : MeasurableSet ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm '' toMeasurable volume S) :=
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurableSet_image.mpr (measurableSet_toMeasurable volume S)
    apply measure_mono_null hsub
    rw [← hmp.measure_preimage hmeas.nullMeasurableSet,
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.preimage_image, measure_toMeasurable, hS]
  have hHT : (μH[(m : ℝ)] : Measure (Fin m → ℝ)) T = 0 := by
    have hcard : (Fintype.card (Fin m) : ℝ) = (m : ℝ) := by simp
    rw [← hcard, hausdorffMeasure_pi_real]
    exact hvolT
  have himg : e '' T = S := by
    ext x; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hy
    · intro hx; exact ⟨(MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm x, ⟨x, hx, rfl⟩, rfl⟩
  rw [← himg]
  have hle := e.toContinuousLinearMap.lipschitzWith.hausdorffMeasure_image_le (Nat.cast_nonneg m) T
  rw [hHT, mul_zero] at hle
  exact le_antisymm hle bot_le

theorem sectionMeasure_fixed_eq_zero {d q N : ℕ} {Ω : Set (E d)}
    (hB : ∀ z ∈ fixed Ω q, ∃ k ≤ N, Detected Ω q z k) :
    sectionMeasure Ω (fixed Ω q) = 0 := by
  suffices hH : (μH[((2 * d - 2 : ℕ) : ℝ)] : Measure (State d)) (fixed Ω q) = 0 by
    unfold sectionMeasure
    exact withDensity_absolutelyContinuous _ _ (Measure.restrict_le_self.absolutelyContinuous hH)
  have hloc : ∀ z ∈ fixed Ω q, ∃ V : Set (State d), IsOpen V ∧ z ∈ V ∧
      (μH[((2 * d - 2 : ℕ) : ℝ)] : Measure (State d)) (fixed Ω q ∩ V) = 0 := by
    intro z hz
    rcases hB z hz with ⟨k, _, hkpos, U, p, x, ⟨⟨hU, hp_cd, a, hL, ha_cd⟩, V, hV, hImg⟩,
      hx, hpx, _, hdisp_cd, hne⟩
    rcases ha_cd x hx with ⟨W, hW, ha_cdOn⟩
    have hex_v : ∃ v : Fin k → E (2 * d - 2), iteratedFDeriv ℝ k (displacement Ω q ∘ p) x v ≠ 0 := by
      by_contra hall; push Not at hall; apply hne; ext v; exact hall v
    rcases hex_v with ⟨v₀, hv₀⟩
    let u₀ : State d := iteratedFDeriv ℝ k (displacement Ω q ∘ p) x v₀
    let α : State d →L[ℝ] ℝ := innerSL ℝ u₀
    let g : E (2 * d - 2) → ℝ := α ∘ (displacement Ω q ∘ p)
    have hg_cd : ContDiffAt ℝ k g x := α.contDiff.contDiffAt.comp x hdisp_cd
    have hg_ne : iteratedFDeriv ℝ k g x ≠ 0 := by
      intro h0
      have h1 : iteratedFDeriv ℝ k g x v₀ = 0 := by rw [h0]; simp
      have h2 := congrFun (congrArg DFunLike.coe (α.iteratedFDeriv_comp_left hdisp_cd le_rfl)) v₀
      simp only [g, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] at h1 h2
      rw [h2] at h1
      have hnorm : ⟪u₀, u₀⟫ = 0 := h1
      exact hv₀ (inner_self_eq_zero.mp hnorm)
    have hg_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k g y ∧ iteratedFDeriv ℝ k g y ≠ 0 := by
      have h1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k g y := hg_cd.eventually (by simp)
      have h2 : ContinuousAt (iteratedFDeriv ℝ k g) x :=
        hg_cd.continuousAt_iteratedFDeriv le_rfl
      exact h1.and (h2.eventually_ne hg_ne)
    have hball_ex : ∃ ρ > 0, Metric.closedBall x ρ ⊆ U ∧
        (∀ y ∈ Metric.ball x ρ, ContDiffAt ℝ k g y ∧ iteratedFDeriv ℝ k g y ≠ 0) := by
      have hev := Filter.Eventually.and (hU.mem_nhds hx) hg_ev
      rw [Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨r₀, hr₀, hr₀_ball⟩
      refine ⟨r₀ / 2, by positivity, ?_, ?_⟩
      · intro y hy
        have hlt : dist y x < r₀ := lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith)
        exact (hr₀_ball hlt).1
      · intro y hy
        have hlt : dist y x < r₀ := lt_trans (Metric.mem_ball.mp hy) (by linarith)
        exact (hr₀_ball hlt).2
    rcases hball_ex with ⟨ρ, hρ, hcb_sub, hball_good⟩
    have hp1 : ContDiffOn ℝ 1 p U := hp_cd.of_le (by exact_mod_cast hkpos)
    have hfd_cont : ContinuousOn (fderiv ℝ p) (Metric.closedBall x ρ) := by
      intro y hy
      have h1 := (hp1.contDiffAt (hU.mem_nhds (hcb_sub hy))).fderiv_right (m := 0) (by norm_cast)
      exact h1.continuousAt.continuousWithinAt
    rcases (isCompact_closedBall x ρ).exists_bound_of_continuousOn hfd_cont with ⟨C, hC⟩
    let K : NNReal := ⟨max C 0, le_max_right _ _⟩
    have hlip : LipschitzOnWith K p (Metric.ball x ρ) := by
      apply (convex_ball x ρ).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      · intro y hy
        exact ((hp1.contDiffAt (hU.mem_nhds (hcb_sub (Metric.ball_subset_closedBall hy)))).differentiableAt (by simp))
      · intro y hy
        have hle := hC y (Metric.ball_subset_closedBall hy)
        exact NNReal.coe_le_coe.mp (le_trans hle (le_max_left C 0))
    let W₀ := interior W
    have hzW₀ : z ∈ W₀ := mem_interior_iff_mem_nhds.mpr (hpx ▸ hW)
    have ha_cont : ContinuousOn a W₀ := (ha_cdOn.mono interior_subset).continuousOn
    let Vz : Set (State d) := V ∩ (W₀ ∩ a ⁻¹' Metric.ball x ρ)
    have hVz_open : IsOpen Vz :=
      hV.inter (ha_cont.isOpen_inter_preimage isOpen_interior Metric.isOpen_ball)
    have hzVz : z ∈ Vz := by
      have hzV : z ∈ V := by
        have : z ∈ p '' U := ⟨x, hx, hpx⟩
        rw [hImg] at this; exact this.2
      have haz : a z = x := by rw [← hpx]; exact hL hx
      exact ⟨hzV, hzW₀, by simp [haz, Metric.mem_ball_self hρ]⟩
    refine ⟨Vz, hVz_open, hzVz, ?_⟩
    let S : Set (E (2 * d - 2)) := {y ∈ Metric.ball x ρ | g y = 0 ∧ iteratedFDeriv ℝ k g y ≠ 0}
    have hsub_img : fixed Ω q ∩ Vz ⊆ p '' S := by
      intro w ⟨hwfix, hwV, _, hwa⟩
      have hwU : w ∈ p '' U := by rw [hImg]; exact ⟨hwfix.1.1, hwV⟩
      rcases hwU with ⟨y, hyU, rfl⟩
      have hyB : y ∈ Metric.ball x ρ := by simpa [hL hyU] using hwa
      refine ⟨y, ⟨hyB, ?_, (hball_good y hyB).2⟩, rfl⟩
      have hdisp0 : displacement Ω q (p y) = 0 := by simp [displacement, hwfix.2]
      simp [g, hdisp0]
    have hvolS : volume S = 0 :=
      volume_zero_set_of_iteratedFDeriv_ne_zero k hkpos (Metric.ball x ρ) g Metric.isOpen_ball
        (fun y hy => (hball_good y hy).1.contDiffWithinAt)
    have hHS : (μH[((2 * d - 2 : ℕ) : ℝ)] : Measure (E (2 * d - 2))) S = 0 :=
      hausdorffMeasure_eq_zero_of_volume_eq_zero hvolS
    have hHimg : (μH[((2 * d - 2 : ℕ) : ℝ)] : Measure (State d)) (p '' S) = 0 := by
      have hlipS : LipschitzOnWith K p S := hlip.mono fun y hy => hy.1
      have hleS := hlipS.hausdorffMeasure_image_le (d := ((2 * d - 2 : ℕ) : ℝ)) (Nat.cast_nonneg _)
      rw [hHS, mul_zero] at hleS
      exact le_antisymm hleS bot_le
    exact measure_mono_null hsub_img hHimg
  choose V hV_open hzV hV_zero using fun z : fixed Ω q => hloc z.1 z.2
  obtain ⟨t, ht_count, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
  have hsub : fixed Ω q ⊆ ⋃ z ∈ t, (fixed Ω q ∩ V z) := by
    intro w hw
    have hmem : w ∈ ⋃ z : fixed Ω q, V z := mem_iUnion.mpr ⟨⟨w, hw⟩, hzV ⟨w, hw⟩⟩
    rw [← ht_cov] at hmem
    rcases mem_iUnion₂.mp hmem with ⟨z, hzt, hwV⟩
    exact mem_iUnion₂.mpr ⟨z, hzt, hw, hwV⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff ht_count).mpr fun z _ => hV_zero z)

end Ivrii.AppendixA
