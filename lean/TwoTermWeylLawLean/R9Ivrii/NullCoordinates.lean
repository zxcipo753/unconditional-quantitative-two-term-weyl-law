module
public import TwoTermWeylLawLean.R9Ivrii.ArcHull

/-! ## Generic isotropic rays and interchange of the omitted slope -/

@[expose] public section
noncomputable section
open Finset
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K : Type} [Field K]

abbrev Others (r : Fin n) := {i : Fin n // i ≠ r}

def others (r : Fin n) (a : Fin n → K) : Others r → K := fun i => a i.val

def short (r : Fin n) (a b : Fin n → K) : Others r ⊕ Fin n → K :=
  Sum.elim (others r a) b

def cone (a : Fin n → K) := 1 + ∑ i, a i ^ 2

structure Generic [Algebra ℝ K] (a b : Fin n → K) : Prop where
  null : cone a = 0
  free : ∀ r, AlgebraicIndependent ℝ (short r a b)

theorem other_card (r : Fin n) : Fintype.card (Others r) = n - 1 := by
  rw [Fintype.card_subtype_compl (· = r)]
  simp

theorem split (r : Fin n) (f : Fin n → K) :
    ∑ i, f i = f r + ∑ i : Others r, f i.val := by
  rw [← add_sum_erase _ _ (mem_univ r)]
  congr 1
  exact sum_subtype _ (fun i => by simp) f

variable {a b : Fin n → K}

theorem last_sq (h : cone a = 0) (r : Fin n) :
    a r ^ 2 = -(1 + ∑ i : Others r, a i.val ^ 2) := by
  unfold cone at h
  rw [split r] at h
  linear_combination h

variable [Algebra ℝ K]

theorem short_right (r : Fin n) (a b : Fin n → K) (i : Fin n) :
    b i ∈ hull (short r a b) :=
  in_hull (short r a b) (.inr i)

theorem short_left (r : Fin n) (b : Fin n → K) (h : cone a = 0) (i : Fin n) :
    a i ∈ hull (short r a b) := by
  have hm : ∀ i : Others r, a i.val ∈ hull (short r a b) :=
    fun i => in_hull (short r a b) (.inl i)
  by_cases hi : i = r
  · subst i
    apply mem_hull.mpr
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [last_sq h]
    apply mem_hull.mp
    exact Subfield.neg_mem _ (Subfield.add_mem _ (Subfield.one_mem _)
      (Subfield.sum_mem _ fun j _ => Subfield.pow_mem _ (hm j) _))
  exact hm ⟨i,hi⟩

theorem generic_of_short (h : cone a = 0) {r : Fin n}
    (hi : AlgebraicIndependent ℝ (short r a b)) : Generic a b := by
  refine ⟨h,fun j => (exchange (w := short j a b) hi ?_ ?_).1⟩
  · simp only [Fintype.card_sum,other_card]
  · rintro (i|i)
    · exact short_left j b h i.val
    · exact short_right j a b i

theorem short_hull {r : Fin n} {I : Type} {v : I → K} (ha : ∀ i, a i ∈ hull v)
    (hb : ∀ i, b i ∈ hull v) : hull (short r a b) ≤ hull v := by
  apply hull_le
  rintro (i|i)
  · exact ha i.val
  · exact hb i

end Ivrii.Formal.NullArc
