module
public import TwoTermWeylLawLean.R9Ivrii.MixedRecovery
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.UniformSearch

/-! # Uniform detection on compact families of regular fixed states -/
@[expose] public section
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace Ivrii
variable {d q k : ℕ} {Ω : Set (E d)} {z : State d} {S : Set (State d)}

theorem Detected.near_section (h : Detected Ω q z k) :
    ∀ᶠ y in 𝓝[sectionSpace Ω] z, Detected Ω q y k := by
  obtain ⟨hk,U,p,x,hp,hx,rfl,hr,hd,hn⟩ := h
  obtain ⟨a,ha,hda⟩ := hp.1.2.2
  obtain ⟨W,hw,hdw⟩ := hda x hx
  obtain ⟨V,hV,he⟩ := hp.2
  have hv : p x ∈ V := (show p x ∈ sectionSpace Ω ∩ V from he ▸ mem_image_of_mem p hx).2
  have ht : ∀ᶠ y in 𝓝 (a (p x)), Detected Ω q (p y) k := by
    rw [ha hx]
    filter_upwards [hp.1.1.mem_nhds hx,eventually_eventually_nhds.mpr hr,
      hd.eventually (by simp), (hd.continuousAt_iteratedFDeriv le_rfl).eventually_ne hn]
      with y hy hr' hd' hn'
    exact ⟨hk,U,p,y,hp,hy,rfl,hr',hd',hn'⟩
  filter_upwards [inter_mem_nhdsWithin _ (hV.mem_nhds hv),
    mem_nhdsWithin_of_mem_nhds ((hdw.contDiffAt hw).continuousAt.eventually ht)] with y hy hy'
  obtain ⟨t,ht',rfl⟩ := (show y ∈ p '' U from he.symm ▸ hy)
  simpa only [ha ht'] using hy'

theorem compact_detection (hc : IsCompact S) (hs : S ⊆ sectionSpace Ω)
    (hd : ∀ z ∈ S, ∃ k, Detected Ω q z k) :
    ∃ N : ℕ, 0 < N ∧ ∀ z ∈ S, ∃ k ≤ N, Detected Ω q z k := by
  choose! k hk using hd
  let T := fun x => {z | Detected Ω q z (k x)}
  have ht (x) (hx : x ∈ S) : T x ∈ 𝓝[S] x :=
    nhdsWithin_mono _ hs (hk x hx).near_section
  obtain ⟨s,_,hsub⟩ := hc.elim_nhdsWithin_subcover T ht
  refine ⟨s.sup k + 1,Nat.succ_pos _,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (hsub hx)
  exact ⟨k y,Nat.le_succ_of_le (Finset.le_sup (f := k) hy),he⟩

theorem compact_order_of_theoremB (hB : TheoremB) (hd : 2 ≤ d) (h : Domain ∞ Ω)
    (hq : 0 < q) (hc : IsCompact S) (hs : S ⊆ fixed Ω q) :
    ∃ N : ℕ, 0 < N ∧ ∀ z ∈ S, ∃ k ≤ N, Detected Ω q z k := by
  refine compact_detection hc (fun _ hz => (hs hz).1.1) ?_
  exact fun z hz => ((theoremA_of_theoremB hB d hd).2 Ω h).1 q hq z (hs hz)

theorem compact_order_five (hd : 2 ≤ d) (h : Domain ∞ Ω)
    (hc : IsCompact S) (hs : S ⊆ fixed Ω 5) :
    ∃ N : ℕ, 0 < N ∧ ∀ z ∈ S, ∃ k ≤ N, Detected Ω 5 z k :=
  compact_detection hc (fun _ hz => (hs hz).1.1) (fun _ hz => detected_five hd h (hs hz))

end Ivrii
