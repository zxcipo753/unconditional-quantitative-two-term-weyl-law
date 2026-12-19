module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.FieldCycle

/-! # Exact contact and reflection identities in the coefficient field -/
@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.AppendixA.Transfer
open Formal
variable {n q : ℕ}

theorem up_contact (G : ℕ → Formal.Graph n) (a : Axes n) (p : ℕ → V n)
    (he : ∀ k, (G k).axes = a) (h : ∀ k, (G k).Incident (p k)) :
    Contact (vecUp p) (vecUp fun k => (G k).normal (p k)) := by
  let x := fun i k => (G k).arg (p k) i
  have hx (i) (k) : constantCoeff (x i k) = 0 := (h k).1 i
  have harg : (fun i => vecUp p (a (some i)) - C (val fun k => (G k).base i)) =
      (fun i => up (x i)) := by
    funext i
    rw [vecUp,← up_C,← up_sub]
    apply congrArg up
    funext k
    simp only [x,Graph.arg,he k]
  refine ⟨a,fun i => val fun k => (G k).base i,up fun k => (G k).height,?_⟩
  dsimp only
  rw [harg]
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rw [show vecUp p (a (some i)) - C (val fun k => (G k).base i) = up (x i) from congrFun harg i,up_constant]
    simp only [hx]
    exact map_zero val
  · rw [vecUp,← up_subst _ x hx]
    exact congrArg up (funext fun k => (he k) ▸ (h k).2)
  · rw [vecUp,← up_one]
    apply congrArg up
    funext k
    simp only [Graph.normal,he k,Equiv.symm_apply_apply]
  · intro i
    rw [vecUp,← up_partial,← up_subst _ x hx,← up_neg]
    apply congrArg up
    funext k
    simp only [Graph.normal,he k,Equiv.symm_apply_apply,x]

theorem up_reflect (u v N : ℕ → V n)
    (h : ∀ k, (N k ⬝ᵥ N k) • (u k - v k) = (2 * (u k ⬝ᵥ N k)) • N k) :
    (vecUp N ⬝ᵥ vecUp N) • (vecUp u - vecUp v) =
      (2 * (vecUp u ⬝ᵥ vecUp N)) • vecUp N := by
  funext j
  rw [Pi.smul_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,smul_eq_mul,
    ← up_dot,← up_dot,← up_two]
  unfold vecUp
  rw [← up_sub,← up_mul,← up_mul,← up_mul]
  exact congrArg up (funext fun k => congrFun (h k) j)

theorem up_cycle (P : ℕ → Formal.Path n) (e : Axes n) (c : ℕ → Vars n → R n)
    (a : Fin q → Axes n)
    (he : ∀ k, NullArc.Start (P k) e (c k))
    (ha : ∀ k (i : Fin q), ((P k).graph i).axes = a i)
    (h : ∀ k, Valid q (P k)) (hj : ∀ k, JetCloses (P k) q k)
    (ht : ∀ k, ∀ i < q, 0 < constantCoeff ((P k).travel i)) : FieldCycle ℝ* n q := by
  let p := fun i k => (P k).p i
  let u := fun i k => (P k).u i
  refine ⟨fun i => vecUp (p i),fun i => vecUp (u i),fun i => up (fun k => (P k).travel i),
    up_full P e c he,?_,?_,?_,?_⟩
  · intro i hi
    rw [← up_dot,← up_one]
    exact congrArg up (funext fun k => (h k).unit i hi)
  · intro i hi
    let N := fun k => ((P k).graph i).normal (p (i+1) k)
    refine ⟨?_,?_,vecUp N,up_contact (fun k => (P k).graph i) (a ⟨i,hi⟩) (p (i+1))
      (fun k => ha k ⟨i,hi⟩) (fun k => (h k).incidence i hi),?_,
      up_reflect (u i) (u (i+1)) N (fun k => (h k).reflection i hi)⟩
    · rw [up_constant]
      exact val_pos (fun k => ht k i hi)
    · funext j
      rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      unfold vecUp
      rw [← up_mul,← up_add]
      exact congrArg up (funext fun k => congrFun ((h k).line i hi) j)
    · rw [← up_dot,up_constant]
      exact val_ne (fun k => (h k).transverse i hi)
  · funext j
    exact up_jet (fun k => (hj k).1 j)
  · funext j
    exact up_jet (fun k => (hj k).2 j)

end Ivrii.AppendixA.Transfer
