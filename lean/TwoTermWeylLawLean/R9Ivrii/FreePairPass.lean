module
public import TwoTermWeylLawLean.R9Ivrii.FreeMiddlePass

/-! # Trimming the first free contact and excluding low degree at the far end -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

theorem Recovers.drop_free (hr : Recovers P (q+1)) (hv : Valid (q+1) P)
    (hf : FreePos P 0) : Recovers (P.suffix 1) q := by
  obtain ⟨a,c,ht,hx⟩ := (hr.reverse hv).trim hv.back (Nat.le_succ q)
    (fun i hi hj => by
      obtain rfl : i = q := by omega
      unfold FreePos
      rw [P.back_contact hj,Nat.sub_self]
      exact hf)
  obtain ⟨u,w,hu,hw,hj⟩ := hv.full_at 1 (by omega)
  have hs : Start (P.suffix 1) u w := ⟨hu,hw,hj⟩
  have hq := hv.suffix (by omega : 1+q ≤ q+1)
  have he : Start ((P.suffix 1).back q) a c := by
    refine ⟨?_,?_,ht.jac⟩
    · simpa [Path.suffix,Path.back,Nat.add_comm 1 q] using ht.first
    · simpa [Path.suffix,Path.back,Nat.add_comm 1 q] using ht.chart
  refine Recovers.front ⟨a,c,he,?_⟩ hq
  rw [← reverse_cut hv hs ht] at hx
  unfold cut at hx
  rw [(reversed_field (PhaseFrac n) hq hu hw he.first he.chart).1] at hx
  simpa only [cut,Path.back,Path.suffix,Nat.sub_zero,Nat.zero_sub,Nat.add_comm 1 q] using hx

theorem through_free_pair (hn : 1 ≤ n) (h : Valid 5 P) (hx : Recovers P 5)
    (hp : ∀ i < 5, ¬ IsHyperplaneStep P i)
    (ha : ¬ FreePos P 0) (hb : FreePos P 1)
    (hc : ¬ FreePos P 2)
    (hs : Start P e b) (hfree : FreeCut (PhaseFrac n) b P 3) :
    ¬ LightMark (P.p 5) := by
  have h4 := h.suffix (by decide : 1+4 ≤ 5)
  have h3 := h4.suffix (by decide : 1+3 ≤ 4)
  obtain ⟨a,c,ha',hc',hj⟩ := h4.full
  obtain ⟨f,d,hf,hd',hk⟩ := h3.full
  have ht : Start (P.suffix 1) a c := ⟨ha',hc',hj⟩
  have hu : Start ((P.suffix 1).suffix 1) f d := ⟨hf,hd',hk⟩
  have hne : ¬ singleField P b ≤ singleField (P.suffix 1) c ⊔
      singleField ((P.suffix 1).suffix 1) d := by
    intro he
    have hm := drop_recovered_head (q := 4) h hs ht (hx.at_start h hs) (by
      rw [pathField_split_C n h4 (by decide : 1 ≤ 4) ht.first ht.chart hu.first hu.chart]
      change _ ≤ _ ⊔ (pathField ℂ φ d 3 ((P.suffix 1).suffix 1)).toSubfield
      exact he.trans (sup_le_sup_left (show singleField ((P.suffix 1).suffix 1) d ≤
        (pathField ℂ φ d 3 ((P.suffix 1).suffix 1)).toSubfield from
          path_mono ℂ φ d (by decide : 1 ≤ 3)) _))
    obtain ⟨l,w,hw,hz⟩ := hm.drop_free h4 hb
    exact three_nonplanar hn h3 hw (hp 3 (by decide)) hz
  have H := free_middle_pass hn (h.prefix (by decide : 3 ≤ 5)) hs ht hu
    (fun hh => hh.elim ha (hp 0 (by decide))) hb (fun hh => hh.elim hc (hp 2 (by decide))) hne
  exact fun hl => (H.step hn (h.prefix (by decide : 4 ≤ 5)) hs (.inl hfree)).last.exclude_light
    hn h hs hl (hx.at_start h hs)

end Ivrii.Formal
