module
public import TwoTermWeylLawLean.R9Ivrii.NullLinear

/-! ## Coordinates of a line in a fixed frame and the hyperplane test -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {S : Type} [CommRing S] (e : Axes n)

def assemble (b : Fin n → S) (x : S) : Axis n → S := fun i =>
  (e.symm i).elim x b

def side (q : Axis n → S) (i : Fin n) := q (e (some i))

def offset (q : Axis n → S) (a : Fin n → S) (i : Fin n) :=
  side e q i - a i * q (e none)

def vector (a : Fin n → S) := assemble e a 1

def foot (b : Fin n → S) := assemble e b 0

omit [CommRing S] in
@[simp] theorem assemble_none (b : Fin n → S) (x : S) : assemble e b x (e none) = x := by
  simp [assemble]

omit [CommRing S] in
@[simp] theorem assemble_some (b : Fin n → S) (x : S) (i : Fin n) :
    assemble e b x (e (some i)) = b i := by simp [assemble]

omit [CommRing S] in
theorem reconstruct (q : Axis n → S) : assemble e (side e q) (q (e none)) = q := by
  funext i
  obtain ⟨_|j,rfl⟩ := e.surjective i <;> simp [side]

theorem on_line (q : Axis n → S) (a : Fin n → S) :
    foot e (offset e q a) + q (e none) • vector e a = q := by
  funext i
  obtain ⟨_|j,rfl⟩ := e.surjective i <;>
    simp [foot,vector,offset,side,mul_comm]

theorem dot_vector (q : Axis n → S) (a : Fin n → S) :
    q ⬝ᵥ vector e a = q (e none) + ∑ i, q (e (some i)) * a i := by
  rw [dotProduct,← Equiv.sum_comp e,Fintype.sum_option]
  simp [vector]

variable {K : Type} [Field K] {a : Fin n → K}

theorem square_vector (a : Fin n → K) : vector e a ⬝ᵥ vector e a = cone a := by
  rw [dot_vector]
  simp [vector,cone,pow_two]

theorem avoids {T : Subfield K} (h : cone a = 0)
    (hs : ∀ r, AlgebraicIndependent T (others r a))
    (hr : ∀ x : T, x ^ 2 ≠ -1) {q : Axis n → K}
    (hq : ∀ i, q i ∈ T) (hn : q ≠ 0) : q ⬝ᵥ vector e a ≠ 0 := by
  rw [dot_vector]
  intro he
  obtain ⟨hc,hd⟩ := linear_test h hs hr ⟨_,hq (e none)⟩ (fun i => ⟨_,hq (e (some i))⟩) he
  apply hn
  funext i
  obtain ⟨_|j,rfl⟩ := e.surjective i
  · exact congrArg Subtype.val hc
  · exact congrArg Subtype.val (hd j)

end Ivrii.Formal.NullArc
