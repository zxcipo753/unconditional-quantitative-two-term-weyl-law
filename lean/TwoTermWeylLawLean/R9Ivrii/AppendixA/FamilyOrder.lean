module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.CycleDescent
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.CyclicTower

/-! # Quantitative detection for compact families of returns on varying tables -/
@[expose] public section
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace Ivrii.AppendixA
variable {X : Type} [TopologicalSpace X] {S : Set X} {d q : ℕ}

theorem compact_positive_sample (hc : IsCompact S) (f : ℕ → X → ℝ)
    (hf : ∀ k, ContinuousOn (f k) S) (hp : ∀ x ∈ S, ∃ k, 0 < k ∧ 0 < f k x) :
    ∃ N : ℕ, 0 < N ∧ ∃ ε > (0 : ℝ), ∀ x ∈ S, ∃ k ≤ N, 0 < k ∧ ε < f k x := by
  choose! k hk using hp
  let T := fun x => {y | f (k x) x / 2 < f (k x) y}
  have ht (x) (hx : x ∈ S) : T x ∈ 𝓝[S] x :=
    (hf _ x hx).preimage_mem_nhdsWithin (Ioi_mem_nhds (half_lt_self (hk x hx).2))
  obtain ⟨s,hs,hsub⟩ := hc.elim_nhdsWithin_subcover T ht
  have hsmall : ∃ ε > (0 : ℝ), ∀ x ∈ s, ε ≤ f (k x) x / 2 := by
    by_cases hn : s.Nonempty
    · obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image s (fun x => f (k x) x / 2) hn
      exact ⟨_,half_pos (hk y (hs y hy)).2,hmin⟩
    exact ⟨1,one_pos,fun x hx => (hn ⟨x,hx⟩).elim⟩
  obtain ⟨ε,hε,hle⟩ := hsmall
  refine ⟨s.sup k + 1,Nat.succ_pos _,ε,hε,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (hsub hx)
  exact ⟨k y,Nat.le_succ_of_le (Finset.le_sup (f := k) hy),(hk y (hs y hy)).1,
    lt_of_le_of_lt (hle y hy) he⟩

structure ReturnFamily (d q : ℕ) (S : Set X) where
  table : X → Set (E d)
  patch : X → Set (E (2*d-2))
  chart : X → E (2*d-2) → State d
  center : X → E (2*d-2)
  domain : ∀ x ∈ S, Domain ∞ (table x)
  valid : ∀ x ∈ S, Chart ∞ (table x) (patch x) (chart x)
  inside : ∀ x ∈ S, center x ∈ patch x
  periodic : ∀ x ∈ S, chart x (center x) ∈ fixed (table x) q
  jets : ∀ k : ℕ, ContinuousOn (fun x =>
    ‖iteratedFDeriv ℝ k (displacement (table x) q ∘ chart x) (center x)‖) S

namespace ReturnFamily
variable (R : ReturnFamily d q S)
def Quantitative : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ ε > (0 : ℝ), ∀ x ∈ S, ∃ k ≤ N,
    Detected (R.table x) q (R.chart x (R.center x)) k ∧
    ε < ‖iteratedFDeriv ℝ k (displacement (R.table x) q ∘ R.chart x) (R.center x)‖

theorem uniform (hc : IsCompact S)
    (h : ∀ x ∈ S, ∃ k, Detected (R.table x) q (R.chart x (R.center x)) k) :
    R.Quantitative := by
  let f := fun (k : ℕ) x =>
    ‖iteratedFDeriv ℝ k (displacement (R.table x) q ∘ R.chart x) (R.center x)‖
  have hp (x) (hx : x ∈ S) : ∃ k, 0 < k ∧ 0 < f k x := by
    obtain ⟨_,hk⟩ := h x hx
    obtain ⟨j,_,hj⟩ := hk.in_chart ((R.valid x hx).lower (by simp)) (R.inside x hx)
    refine ⟨j,?_,norm_pos_iff.mpr hj⟩
    apply Nat.pos_of_ne_zero
    rintro rfl
    apply hj
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_zero,Function.comp_apply,displacement,(R.periodic x hx).2,
      sub_self,norm_zero]
  obtain ⟨N,hN,ε,hε,hf⟩ := compact_positive_sample hc f R.jets hp
  refine ⟨N,hN,ε,hε,?_⟩
  intro x hx
  obtain ⟨k,hk,hp',he⟩ := hf x hx
  obtain ⟨hr,hd⟩ := (R.periodic x hx).1.chart_smooth (R.domain x hx) le_rfl (R.valid x hx)
    (R.inside x hx) rfl
  exact ⟨k,hk,⟨hp',_,_,_,(R.valid x hx).lower (by simp),R.inside x hx,rfl,hr,
    hd.of_le (by simp),norm_pos_iff.mp (hε.trans he)⟩,he⟩

theorem of_theoremB (hc : IsCompact S) (hd : 2 ≤ d) (hq : 0 < q) (hB : TheoremB) :
    R.Quantitative := R.uniform hc fun x hx =>
  ((theoremA_of_theoremB hB d hd).2 _ (R.domain x hx)).1 q hq _ (R.periodic x hx)

theorem through_five (hc : IsCompact S) (hd : 2 ≤ d) (hq : 0 < q) (hl : q ≤ 5) :
    R.Quantitative := by
  apply R.uniform hc
  intro x hx
  cases d with
  | zero => omega
  | succ n =>
    by_contra hf
    obtain ⟨P,hP,hi,hpos⟩ := flat_return_action (R.domain x hx) hq (R.periodic x hx) hf
    rw [Formal.formal_upto_five (by omega) hl hP hi,map_zero] at hpos
    exact lt_irrefl _ hpos

end ReturnFamily
end Ivrii.AppendixA
