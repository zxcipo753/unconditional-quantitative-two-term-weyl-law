module
public import TwoTermWeylLawLean.R9Ivrii.Kernel
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! ## Quadratic steps of the square-class kernel

For an arbitrary subfield, adjoining a square root gives a quadratic
normal form even if the root was already present. When a square lands
back in the lower field, either its root or that root times the new
generator is in the lower field. -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal

variable {L : Type} [Field L] {F : Subfield L} {r y : L}

def insertRoot (F : Subfield L) (r : L) : Subfield L :=
  (IntermediateField.adjoin F ({r} : Set L)).toSubfield

theorem le_insertRoot (F : Subfield L) (r : L) : F ≤ insertRoot F r := by
  intro x hx
  exact (IntermediateField.adjoin F ({r} : Set L)).algebraMap_mem ⟨x,hx⟩

theorem root_mem (F : Subfield L) (r : L) : r ∈ insertRoot F r :=
  IntermediateField.subset_adjoin F _ (Set.mem_singleton r)

theorem quadratic_form (hr : r ^ 2 ∈ F) (hy : y ∈ insertRoot F r) :
    ∃ a ∈ F, ∃ b ∈ F, y = a + b*r := by
  have hi : IsAlgebraic F r := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (A := L) (⟨_, hr⟩ : F)
  change y ∈ (IntermediateField.adjoin F ({r} : Set L)).toSubalgebra at hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi] at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0,F.zero_mem,1,F.one_mem,by rw [Set.mem_singleton_iff.mp hx, one_mul, zero_add]⟩
  | algebraMap x => exact ⟨x,x.2,0,F.zero_mem,by rw [zero_mul, add_zero]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨c,hc,d,hd,rfl⟩ := hy
    exact ⟨a+c,F.add_mem ha hc,b+d,F.add_mem hb hd,by ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨c,hc,d,hd,rfl⟩ := hy
    exact ⟨a*c + b*d*r^2,F.add_mem (F.mul_mem ha hc) (F.mul_mem (F.mul_mem hb hd) hr),
      a*d + b*c,F.add_mem (F.mul_mem ha hd) (F.mul_mem hb hc),by ring⟩

theorem quadratic_descent [CharZero L] (hr : r ^ 2 ∈ F)
    (hy : y ∈ insertRoot F r) (hs : y ^ 2 ∈ F) : y ∈ F ∨ y * r ∈ F := by
  obtain ⟨a,ha,b,hb,rfl⟩ := quadratic_form hr hy
  by_cases hz : a = 0
  · right
    rw [hz, zero_add, mul_assoc, ← sq]
    exact F.mul_mem hb hr
  by_cases hb0 : b = 0
  · left
    rw [hb0, zero_mul, add_zero]
    exact ha
  have htwo : (2 : L) ∈ F := by rw [← one_add_one_eq_two]; exact F.add_mem F.one_mem F.one_mem
  have hm : r ∈ F := by
    have he : r = ((a + b*r)^2 - a^2 - b^2*r^2) / (2*a*b) := by
      field_simp
      ring
    rw [he]
    exact F.div_mem (F.sub_mem (F.sub_mem hs (F.pow_mem ha _))
      (F.mul_mem (F.pow_mem hb _) hr)) (F.mul_mem (F.mul_mem htwo ha) hb)
  exact Or.inl (F.add_mem ha (F.mul_mem hb hm))

open MvPolynomial
variable {n : ℕ} [Algebra ℝ L] {c : Vars n → L} {H G : Subfield L}

theorem linePoly_mem (c : Vars n → L) (D : Pol n) :
    aeval c D ∈ IntermediateField.adjoin ℝ (Set.range c) := by
  let E := IntermediateField.adjoin ℝ (Set.range c)
  induction D using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact E.algebraMap_mem a
  | add _ _ ha hb => rw [map_add]; exact E.add_mem ha hb
  | mul_X _ j ha =>
    rw [map_mul, aeval_X]
    exact E.mul_mem ha (IntermediateField.subset_adjoin ℝ _ (Set.mem_range_self j))

theorem KernelBound.of_preserves (c : Vars n → L) (h : PreservesSquares F H) :
    KernelBound c F H := by
  refine ⟨h.1, fun y hy hs => ⟨[],y,h.2 y hy hs,?_⟩⟩
  simp [discProd]

theorem KernelBound.extend (h : KernelBound c F H) (hs : PreservesSquares H G) :
    KernelBound c F G :=
  ⟨h.1.trans hs.1, fun y hy h2 => h.2 y (hs.2 _ hy (h.1 h2)) h2⟩

theorem KernelBound.radical [CharZero L] (h : KernelBound c F H)
    (Q : Quadric n) (hr : r ^ 2 = aeval c Q.disc) (hrF : r ^ 2 ∈ F) :
    KernelBound c F (insertRoot H r) := by
  refine ⟨h.1.trans (le_insertRoot _ _), fun y hy hs => ?_⟩
  rcases quadratic_descent (h.1 hrF) hy (h.1 hs) with h0 | h1
  · exact h.2 y h0 hs
  · obtain ⟨Qs,z,hz,he⟩ := h.2 _ h1 (by rw [mul_pow]; exact F.mul_mem hs hrF)
    refine ⟨Q :: Qs,z,hz,?_⟩
    change z ^ 2 = y ^ 2 * aeval c (Q.disc * discProd Qs)
    rw [he, mul_pow, hr, map_mul, mul_assoc]

end Ivrii.Formal
