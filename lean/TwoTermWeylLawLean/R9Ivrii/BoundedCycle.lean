module
public import TwoTermWeylLawLean.R9Ivrii.NoTriangleJet

/-! ## Passing a bounded return order to a finite Taylor jet -/

public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal
open scoped Topology ContDiff
namespace Ivrii

variable {n q m : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}
    {Z Y : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : Z}

theorem agree_bounded {f g : Z → Y} (v : Vars n → Z) (L : Y →L[ℝ] ℝ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hn : ∀ k ≤ m, iteratedFDeriv ℝ k (fun y => f y - g y) x = 0) :
    jet m (taylorAt v x (L ∘ f)) = jet m (taylorAt v x (L ∘ g)) := by
  apply jet_eq_iff.mpr
  intro d hd
  have hk : d.toMultiset.toList.length ≤ m := by
    rw [Multiset.length_toList,Finsupp.card_toMultiset]
    exact hd
  have he := mixed_flat v d.toMultiset.toList L (hf.sub hg) (hn _ hk)
  have hh : coeff d (taylorAt v x (L ∘ (fun y => f y - g y))) = 0 := by
    rw [taylorAt_coeff,he,zero_div]
  have hl : (L ∘ (fun y => f y - g y)) = (fun y => (L ∘ f) y - (L ∘ g) y) := by
    ext
    simp
  rw [hl,taylorAt_sub v (L.contDiff.contDiffAt.comp x hf)
    (L.contDiff.contDiffAt.comp x hg),map_sub,sub_eq_zero] at hh
  exact hh

theorem bounded_return_cycle (h : Domain ∞ Ω) (hq : 0 < q) (hz : z ∈ fixed Ω q)
    (hn : ¬∃ k ≤ m, Detected Ω q z k) :
    ∃ A : Ivrii.Formal.Path n, Valid q A ∧ JetCloses A q m ∧
      ∀ i < q, 0 < constantCoeff (A.travel i) := by
  obtain ⟨U,p,x,hp,hx,rfl⟩ := h.section_chart hz.1.1
  obtain ⟨v,hv⟩ := hp.formal_full h hx
  have hd := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)
  have hs := hp.section_near hx
  obtain ⟨A,hA,hP,hD,hT⟩ := orbit_valid h hd hs hz.1 v hv hq
  have hd' := (orbitChart_smooth h hd hs hz.1 q le_rfl).1
  have he : ∀ k ≤ m, iteratedFDeriv ℝ k (fun y => orbitChart Ω p q y - p y) x = 0 := by
    change ∀ k ≤ m, iteratedFDeriv ℝ k (displacement Ω q ∘ p) x = 0
    intro k hk
    by_cases hk' : k = 0
    · subst k
      apply norm_eq_zero.mp
      rw [norm_iteratedFDeriv_zero,Function.comp_apply,displacement,hz.2,sub_self,norm_zero]
    obtain ⟨hs',hf⟩ := hz.1.chart_smooth h le_rfl hp hx rfl
    by_contra hne
    exact hn ⟨k,hk,Nat.pos_of_ne_zero hk',U,p,x,hp.lower (by simp),hx,rfl,
      hs',hf.of_le (by simp),hne⟩
  refine ⟨A,hA,⟨fun i => ?_,fun i => ?_⟩,hT⟩
  · rw [hD]
    exact agree_bounded v ((coordLinear i).comp (Ball.direction _)) hd' hd he
  · rw [hP]
    exact agree_bounded v ((coordLinear i).comp (Ball.location _)) hd' hd he

theorem bounds_three {d : ℕ} (hd : 2 ≤ d) : Bounds d 3 2 ∞ := by
  cases d with
  | zero => omega
  | succ n =>
    intro Ω h z hz
    by_contra hn
    obtain ⟨A,hA,hc,ht⟩ := bounded_return_cycle h (by decide) hz hn
    exact no_positive_triangle_jet hA hc ht

end Ivrii
