module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.DifferentialLift

/-! # Building the ranked family from finitely many elements and commuting derivations -/
@[expose] public section
noncomputable section
open Set MvPowerSeries
namespace Ivrii.AppendixA.Diff
variable {σ ι A : Type} [CommRing A] {D : σ → Derivation ℤ A A}

def Commutes (D : σ → Derivation ℤ A A) : Prop := ∀ i j x, D i (D j x) = D j (D i x)

def iter (D : σ → Derivation ℤ A A) : List σ → A → A
  | [], x => x
  | i :: l, x => iter D l (D i x)

theorem Commutes.perm (h : Commutes D) {l k : List σ} (he : l.Perm k) (x : A) :
    iter D l x = iter D k x := by
  induction he generalizing x with
  | nil => rfl
  | cons i _ ih => exact ih _
  | swap i j l => simp only [iter,h i j]
  | trans _ _ ih ij => exact (ih x).trans (ij x)

theorem Commutes.through (h : Commutes D) (l : List σ) (i : σ) (x : A) :
    D i (iter D l x) = iter D l (D i x) := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih => rw [iter,iter,ih,h]

def jet (D : σ → Derivation ℤ A A) (x : A) (d : σ →₀ ℕ) :=
  iter D d.toMultiset.toList x

theorem jet_zero (x : A) : jet D x 0 = x := by simp [jet,iter]

theorem Commutes.succ (h : Commutes D) (x : A) (d : σ →₀ ℕ) (j : σ) :
    jet D x (d + Finsupp.single j 1) = jet D (D j x) d := by
  have he : (d + Finsupp.single j 1).toMultiset.toList.Perm (j :: d.toMultiset.toList) := by
    rw [← Multiset.coe_eq_coe,Multiset.coe_toList,Finsupp.toMultiset_add,
      Finsupp.toMultiset_single,one_nsmul,← Multiset.cons_coe,Multiset.coe_toList,
      add_comm,Multiset.singleton_add]
  exact h.perm he x

def entries (D : σ → Derivation ℤ A A) (g : ι → A) (a : Slot σ ι) := jet D (g a.2) a.1

theorem Commutes.prolongs {F : Type} [Field F] {d : σ → Derivation ℤ F F}
    (h : Commutes d) (g : ι → F) : Prolongs d (entries d g) := by
  intro j a
  simp only [entries,move,h.succ]
  exact h.through _ _ _

def algebra (D : σ → Derivation ℤ A A) (g : ι → A) :=
  Subring.closure (range (entries D g))

theorem generator_mem (g : ι → A) (i : ι) : g i ∈ algebra D g :=
  Subring.subset_closure ⟨(0,i),jet_zero _⟩

theorem Commutes.closed (h : Commutes D) (g : ι → A) (i : σ) {x : A}
    (hx : x ∈ algebra D g) : D i x ∈ algebra D g := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    apply Subring.subset_closure
    refine ⟨move a (Finsupp.single i 1),?_⟩
    simp only [entries,move,h.succ]
    exact (h.through _ _ _).symm
  | zero => rw [map_zero]; exact Subring.zero_mem _
  | one => rw [Derivation.map_one_eq_zero]; exact Subring.zero_mem _
  | add _ _ _ _ ih ij => rw [map_add]; exact Subring.add_mem _ ih ij
  | neg _ _ ih => rw [map_neg]; exact Subring.neg_mem _ ih
  | mul _ _ hx hy ih ij =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact (algebra D g).add_mem ((algebra D g).mul_mem hx ij) ((algebra D g).mul_mem hy ih)

end Ivrii.AppendixA.Diff
