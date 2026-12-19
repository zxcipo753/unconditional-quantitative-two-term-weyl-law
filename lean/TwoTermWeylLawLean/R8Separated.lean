module
public import TwoTermWeylLawLean.R8Cycle

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

def predQ (q i : ℕ) := if i=1 then q else i-1

theorem separated_pair (hq : 4 ≤ q) (P : ℕ → Prop)
    (h : ∀ i ∈ Icc 1 q, ∃ r ∈ Icc 1 q, r ≠ i ∧ r ≠ succQ q i ∧ P r) :
    ∃ r ∈ Icc 1 q, ∃ s ∈ Icc 1 q, P r ∧ P s ∧ r ≠ s ∧
      predQ q r ≠ s ∧ predQ q s ≠ r := by
  obtain ⟨r,hr,_,_,hp⟩ := h 1 ⟨le_rfl,by omega⟩
  obtain ⟨s,hs,hsr,hs',hu⟩ := h r hr
  have r₁ := hr.1
  have r₂ := hr.2
  have s₁ := hs.1
  have s₂ := hs.2
  have hne : predQ q s ≠ r := by
    unfold succQ at hs'
    unfold predQ
    split_ifs at * <;> omega
  by_cases he : predQ q r = s
  · obtain ⟨t,ht,hts,ht',hv⟩ := h s hs
    have t₁ := ht.1
    have t₂ := ht.2
    have hne' : predQ q t ≠ s := by
      unfold succQ at ht'
      unfold predQ
      split_ifs at * <;> omega
    by_cases he' : predQ q s = t
    · refine ⟨r,hr,t,ht,hp,hv,?_,he.trans_ne hts.symm,?_⟩ <;>
        unfold predQ at * <;> split_ifs at * <;> omega
    exact ⟨s,hs,t,ht,hu,hv,hts.symm,he',hne'⟩
  exact ⟨r,hr,s,hs,hp,hu,hsr.symm,he,hne⟩

end Weyl.Jet.Infinite
