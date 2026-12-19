module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.DerivativeField

/-! # The first derivative of a dependent entry is rational in strictly earlier entries -/
@[expose] public section
noncomputable section
open Set Finsupp
namespace Ivrii.AppendixA.Diff
variable {σ ι F : Type} [LinearOrder σ] [LinearOrder ι] [Field F]

variable {v : Slot σ ι → F} {D : σ → Derivation ℤ F F} {a b : Slot σ ι}

def earlier (v : Slot σ ι → F) (a : Slot σ ι) : Set F :=
  v '' {b | key b < key a}

def Dependent (v : Slot σ ι → F) (a : Slot σ ι) : Prop :=
  IsAlgebraic (Subfield.closure (earlier v a)) (v a)

def Prolongs (D : σ → Derivation ℤ F F) (v : Slot σ ι → F) : Prop :=
  ∀ j a, D j (v a) = v (move a (single j 1))

omit [Field F] in
theorem earlier_mono (h : key a < key b) : earlier v a ⊆ earlier v b := by
  rintro _ ⟨c,hc,rfl⟩
  exact ⟨c,lt_trans hc h,rfl⟩

omit [Field F] in
theorem earlier_self (v : Slot σ ι → F) (h : key a < key b) : v a ∈ earlier v b :=
  ⟨a,h,rfl⟩

theorem Prolongs.earlier [CharZero F] (h : Prolongs D v) (ha : Dependent v a) (j : σ) :
    v (move a (single j 1)) ∈ Subfield.closure (Diff.earlier v (move a (single j 1))) := by
  have hl := key_succ a j
  have ht := Subfield.closure_mono (earlier_mono (v := v) hl)
  rw [← h j a]
  apply derivative_in ht _ (Subfield.subset_closure (earlier_self v hl)) ha
  intro x hx
  apply field_derivative ht _ hx
  rintro _ ⟨b,hb,rfl⟩
  rw [h]
  exact Subfield.subset_closure (earlier_self v (key_move hb _))

theorem Prolongs.equation [CharZero F] (h : Prolongs D v) (ha : Dependent v a) (j : σ) :
    let b := move a (single j 1)
    ∃ s ∈ Subring.closure (Diff.earlier v b), s ≠ 0 ∧
      s * v b ∈ Subring.closure (Diff.earlier v b) := by
  intro b
  by_cases hv : v b = 0
  · exact ⟨1,Subring.one_mem _,one_ne_zero,by rw [hv,mul_zero]; exact Subring.zero_mem _⟩
  obtain ⟨x,hx,y,hy,he⟩ := Subfield.mem_closure_iff.mp (h.earlier ha j)
  have hy0 : y ≠ 0 := fun h₀ => hv (he.symm.trans (by rw [h₀,div_zero]))
  exact ⟨y,hy,hy0,by rw [show v b = x / y from he.symm,mul_div_cancel₀ _ hy0]; exact hx⟩

end Ivrii.AppendixA.Diff
