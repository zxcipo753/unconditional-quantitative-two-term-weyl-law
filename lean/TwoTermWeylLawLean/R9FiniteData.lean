module
public import TwoTermWeylLawLean.R9Realize

@[expose] public section
noncomputable section
open MvPowerSeries Matrix Ivrii.Formal
namespace Weyl.Jet.Bridge
variable {n q : ℕ} {K : Type} [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Ivrii.AppendixA.Diff Set

def sample (P : Cycle ℝ* n q) (r : Fin q → Ambient n) : Set (Ambient n) :=
  tests P ∪ range (fun i : Fin (q+1) × Axis n => P.p i.1 i.2) ∪
    range (fun i : Fin (q+1) × Axis n => P.u i.1 i.2) ∪
    range (fun i : Fin q => P.t i) ∪ range r

theorem finite_sample (P : Cycle ℝ* n q) (r : Fin q → Ambient n) :
    (sample P r).Finite := by
  have h : (tests P).Finite := (finite_singleton _).union (finite_range _)
  exact (((h.union (finite_range _)).union (finite_range _)).union
    (finite_range _)).union (finite_range _)

theorem choose_point (P : Cycle ℝ* n q) (r : Fin q → Ambient n)
    (hr : ∀ i, r i ^ 2 = P.t i) :
    ∃ (T : Model n) (a : Descent P T), ∀ i < q, 0 < constantCoeff (T.m (a.t i)) := by
  obtain ⟨L,_,_,_,_,hl⟩ := phase_points n
  let _ : IsDomain (Ambient n) := NoZeroDivisors.to_isDomain _
  obtain ⟨T,h,he⟩ := realize L hl (finite_sample P r)
  have ht : ∀ g : T.B, T.B.subtype g ∈ tests P → constantCoeff (T.m g) ≠ 0 := by
    intro g hg
    exact he g.val (.inl (.inl (.inl (.inl hg)))) (test_nonzero P hg)
  simp only [sample,union_subset_iff,range_subset_iff] at h
  obtain ⟨⟨⟨⟨_,hp⟩,hu⟩,htm⟩,hs⟩ := h
  let p := fun (i : ℕ) (j : Axis n) => if hi : i ≤ q then
    (⟨_,hp (⟨i,Nat.lt_succ_of_le hi⟩,j)⟩ : T.B) else 0
  let u := fun (i : ℕ) (j : Axis n) => if hi : i ≤ q then
    (⟨_,hu (⟨i,Nat.lt_succ_of_le hi⟩,j)⟩ : T.B) else 0
  let t := fun i => if hi : i < q then (⟨_,htm ⟨i,hi⟩⟩ : T.B) else 0
  have ht' (i) (hi : i < q) : T.B.subtype (t i) = P.t i := by
    simp only [t,dite_eq_left hi]; rfl
  refine ⟨T,⟨p,u,t,?_,?_,ht',ht⟩,?_⟩
  · intro i hi; funext j; simp only [Function.comp_apply,p,dite_eq_left hi]; rfl
  · intro i hi; funext j; simp only [Function.comp_apply,u,dite_eq_left hi]; rfl
  intro i hi
  let j : Fin q := ⟨i,hi⟩
  let y : T.B := ⟨r j,hs j⟩
  have hy : y ^ 2 = t i := by
    apply T.B.subtype_injective
    rw [map_pow,ht' i hi]
    exact hr j
  have hn : r j ≠ 0 := by
    intro hz
    have ha := P.positive j hi
    rw [← hr j,hz,zero_pow (by decide : 2 ≠ 0),map_zero] at ha
    exact lt_irrefl _ ha
  change 0 < constantCoeff (T.m (t i))
  rw [← hy,map_pow,map_pow]
  exact sq_pos_of_ne_zero (he (r j) (.inr ⟨j,rfl⟩) hn)

end Weyl.Jet.Bridge
