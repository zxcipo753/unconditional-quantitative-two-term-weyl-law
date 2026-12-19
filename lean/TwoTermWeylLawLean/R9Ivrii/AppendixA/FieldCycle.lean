module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.SequenceSeries
public import TwoTermWeylLawLean.R9Ivrii.MarkedCut

/-! # Closed positive formal orbits over an ordered field -/
@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.AppendixA.Transfer
open Formal
variable {F : Type} [Field F] [LinearOrder F] {n q : ℕ}
abbrev Vec (F : Type) (n : ℕ) := Axis n → MvPowerSeries (Vars n) F

def FullAt (p u : Vec F n) : Prop :=
  ∃ (e : Axes n) (c : Vars n → MvPowerSeries (Vars n) F), constantCoeff (u (e none)) ≠ 0 ∧
    (∀ i, u (e (some i)) = c (.inl i) * u (e none) ∧
      p (e (some i)) = c (.inr i) + c (.inl i) * p (e none)) ∧
    (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0

def Contact (p N : Vec F n) : Prop :=
  ∃ (a : Axes n) (b : Fin n → F) (H : MvPowerSeries (Fin n) F),
    let x := fun i => p (a (some i)) - C (b i)
    (∀ i, constantCoeff (x i) = 0) ∧ p (a none) = subst x H ∧
    N (a none) = 1 ∧ ∀ i, N (a (some i)) = -subst x (pderiv i H)

def FieldCycle (F : Type) [Field F] [LinearOrder F] (n q : ℕ) : Prop :=
  ∃ (p u : ℕ → Vec F n) (t : ℕ → MvPowerSeries (Vars n) F),
    FullAt (p 0) (u 0) ∧
    (∀ i ≤ q, u i ⬝ᵥ u i = 1) ∧
    (∀ i < q, 0 < constantCoeff (t i) ∧ p (i+1) = p i + t i • u i ∧
      ∃ N, Contact (p (i+1)) N ∧ constantCoeff (u i ⬝ᵥ N) ≠ 0 ∧
      (N ⬝ᵥ N) • (u i - u (i+1)) = (2 * (u i ⬝ᵥ N)) • N) ∧
    u q = u 0 ∧ p q = p 0

def vecUp (v : ℕ → V n) : Vec ℝ* n := fun i => up (fun k => v k i)

theorem up_dot (u v : ℕ → V n) :
    up (fun k => u k ⬝ᵥ v k) = vecUp u ⬝ᵥ vecUp v := by
  have he : pack (fun k => u k ⬝ᵥ v k) =
      (fun i => pack (fun k => u k i)) ⬝ᵥ (fun i => pack (fun k => v k i)) := by
    apply pack_ext
    intro k
    rw [RingHom.map_dotProduct]
    simp only [Function.comp_def,eval_pack]
  unfold up
  rw [he,RingHom.map_dotProduct]
  rfl

theorem det_val {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → Seq)
    (h : ∀ k, (Matrix.of fun i j => A i j k).det ≠ 0) :
    (Matrix.of fun i j => val (A i j)).det ≠ 0 := by
  change (val.mapMatrix (Matrix.of A)).det ≠ 0
  rw [← RingHom.map_det]
  apply val_ne
  intro k
  change ev k (Matrix.of A).det ≠ 0
  rw [RingHom.map_det]
  exact h k

theorem up_full (P : ℕ → Formal.Path n) (e : Axes n) (c : ℕ → Vars n → R n)
    (h : ∀ k, NullArc.Start (P k) e (c k)) :
    FullAt (vecUp fun k => (P k).p 0) (vecUp fun k => (P k).u 0) := by
  refine ⟨e,fun i => up fun k => c k i,?_,?_,?_⟩
  · rw [vecUp,up_constant]
    exact val_ne (fun k => (h k).first)
  · intro i
    unfold vecUp
    constructor
    · rw [← up_mul]
      exact congrArg up (funext fun k => ((h k).chart i).1)
    · rw [← up_mul,← up_add]
      exact congrArg up (funext fun k => ((h k).chart i).2)
  · simp_rw [← up_partial,up_constant]
    exact det_val (ι := Vars n) (fun i j k => constantCoeff (pderiv j (c k i))) (fun k => (h k).jac)

end Ivrii.AppendixA.Transfer
