module
public import TwoTermWeylLawLean.R9Ivrii.SeparatedHigh
public import TwoTermWeylLawLean.R9Ivrii.FreeWings

/-! # Five alternating marks cannot recover the direction -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

open RegularWord
theorem alternating_five_exclude (h : Valid 5 P) (hx : Recovers P 5)
    (hA : HighMirror (P.graph 0)) (hB : FreePos P 1)
    (hC : HighMirror (P.graph 2)) (hD : FreePos P 3)
    (hE : HighMirror (P.graph 4)) : False := by
  let Q := P.suffix 1
  let S := Q.suffix 1
  let U := S.suffix 1
  let V := U.suffix 1
  have h1 : Valid 4 Q := h.suffix (by decide : 1+4 ≤ 5)
  have h2 : Valid 3 S := h1.suffix (by decide : 1+3 ≤ 4)
  have h3 : Valid 2 U := h2.suffix (by decide : 1+2 ≤ 3)
  have h4 : Valid 1 V := h3.suffix (by decide : 1+1 ≤ 2)
  obtain ⟨e,b,hb,hb',hb''⟩ := h.full
  obtain ⟨a,c,hc,hc',hc''⟩ := h1.full
  obtain ⟨f,d,hd,hd',hd''⟩ := h2.full
  obtain ⟨k,t,ht,ht',ht''⟩ := h3.full
  obtain ⟨l,u,hu,hu',hu''⟩ := h4.full
  have sa : Start P e b := ⟨hb,hb',hb''⟩
  have sb : Start Q a c := ⟨hc,hc',hc''⟩
  have sc : Start S f d := ⟨hd,hd',hd''⟩
  have sd : Start U k t := ⟨ht,ht',ht''⟩
  have se : Start V l u := ⟨hu,hu',hu''⟩
  obtain ⟨_,ha,hc₁⟩ := free_wings (h.prefix (by decide : 3 ≤ 5)) sa sb sc hA hB hC
  obtain ⟨hz,hc₂,he⟩ := free_wings h2 sc sd se hC hD hE
  let K := marked Q c 3
  have hv := h1.prefix (by decide : 3 ≤ 4)
  have hl : RegularOver (singleField S d ⊔ singleField Q c) K := by
    have hh := ((hv.free_layer sb (.inl hD)).resolve_right (fun he => by omega)).2
    rw [marked,pathField_split_C n (hv.prefix (by decide : 2 ≤ 3)) (by decide : 1 ≤ 2)
      hc hc' hd hd'] at hh
    rw [sup_comm]
    exact hh
  have hr : RegularOver (singleField S d ⊔ singleField U t) K := by
    have hh := ((hv.left_free_layer sb sc (.inl hB)).resolve_right (fun he => by omega)).2
    rw [marked,pathField_split_C n (h2.prefix (by decide : 2 ≤ 3)) (by decide : 1 ≤ 2)
      hd hd' ht ht'] at hh
    exact hh
  rw [sup_comm] at hl
  apply separated_high ha hc₁ hc₂ he hz hl hr
  have hy := hx.scale_at h sa (by decide : 3 ≤ 5) k
  rw [pathField_split_C n h (by decide : 1 ≤ 5) hb hb' hc hc'] at hy
  change _ ∈ _ ⊔ (pathField ℂ φ c 4 Q).toSubfield at hy
  rw [pathField_split_C n h1 (by decide : 3 ≤ 4) hc hc' hu hu'] at hy
  have eq : Q.suffix 3 = V := by simp [V,U,S,Path.suffix,← Nat.add_assoc]
  rw [eq] at hy
  exact hy

end Ivrii.Formal
