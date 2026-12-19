module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.LeaderEquation

/-! # All further derivatives use the same denominator -/
@[expose] public section
noncomputable section
open Set Finsupp
namespace Ivrii.AppendixA.Diff
variable {σ ι F : Type} [LinearOrder σ] [LinearOrder ι] [Field F]

variable {v : Slot σ ι → F} {D : σ → Derivation ℤ F F} {a b : Slot σ ι}

def LinearEntry (v : Slot σ ι → F) (a : Slot σ ι) (s : F) : Prop :=
  s ∈ Subring.closure (earlier v a) ∧ s * v a ∈ Subring.closure (earlier v a)

theorem Prolongs.lower (h : Prolongs D v) (j : σ) {x : F}
    (hx : x ∈ Subring.closure (Diff.earlier v a)) :
    D j x ∈ Subring.closure (Diff.earlier v (move a (single j 1))) := by
  let L := Subring.closure (Diff.earlier v (move a (single j 1)))
  have hl := Subring.closure_mono (earlier_mono (v := v) (key_succ a j))
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨b,hb,rfl⟩ := hx
    rw [h]
    exact Subring.subset_closure (earlier_self _ (key_move hb _))
  | zero => rw [map_zero]; exact L.zero_mem
  | one => rw [Derivation.map_one_eq_zero]; exact L.zero_mem
  | add x y _ _ ix iy => rw [map_add]; exact L.add_mem ix iy
  | neg x _ ix => rw [map_neg]; exact L.neg_mem ix
  | mul x y hx hy ix iy =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact L.add_mem (L.mul_mem (hl hx) iy) (L.mul_mem (hl hy) ix)

theorem LinearEntry.next {s : F} (he : LinearEntry v a s) (h : Prolongs D v) (j : σ) :
    LinearEntry v (move a (single j 1)) s := by
  have hl := key_succ a j
  have ht := h.lower j he.2
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h j a] at ht
  have hm := (Subring.closure (earlier v (move a (single j 1)))).mul_mem
    (Subring.subset_closure (earlier_self v hl)) (h.lower j he.1)
  exact ⟨Subring.closure_mono (earlier_mono hl) he.1,by
    simpa using Subring.sub_mem _ ht hm⟩

omit [LinearOrder σ] in
theorem offset_induction (P : (σ →₀ ℕ) → Prop) (h0 : P 0)
    (h : ∀ c j, P c → P (c + single j 1)) (c : σ →₀ ℕ) : P c := by
  induction c using Finsupp.induction₂ with
  | zero => exact h0
  | add_single j n c _ hne ih =>
    clear hne
    induction n with
    | zero => simpa using ih
    | succ n hn =>
      rw [single_add,← add_assoc]
      exact h _ _ hn

theorem LinearEntry.prolong {s : F} (he : LinearEntry v a s) (h : Prolongs D v)
    (c : σ →₀ ℕ) : LinearEntry v (move a c) s := by
  induction c using offset_induction with
  | h0 => simpa [move] using he
  | h c j ih =>
    rw [← move_move]
    exact ih.next h j

omit [LinearOrder σ] in
theorem offset_cases (c : σ →₀ ℕ) : c = 0 ∨ ∃ j d, c = single j 1 + d := by
  induction c using offset_induction with
  | h0 => exact .inl rfl
  | h c j _ => exact .inr ⟨j,c,add_comm _ _⟩

end Ivrii.AppendixA.Diff
