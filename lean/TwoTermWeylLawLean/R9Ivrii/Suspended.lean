module
public import TwoTermWeylLawLean.R9Ivrii.LocalEmbedding

/-! ## Smooth flow hypersurfaces by suspension, §18.3

Recover a local previous contact by solving for a *signed* boundary time.
This gives an inverse to the parametrization even when other contacts
occur elsewhere on the same infinite line. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace Ivrii

variable {d k : ℕ} {Ω : Set (E d)} {z : State d} {t : ℝ} {S : Set (State d)}

theorem along_back (z : State d) (t : ℝ) : along (along (z,t), -t) = z := by
  simp only [along, ray, pos_state, vel_state, neg_smul, add_neg_cancel_right, eta_state]

theorem earlier_time (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω) (t : ℝ) :
    ∃ τ : State d → ℝ, ContDiffAt ℝ ∞ τ (along (z,t)) ∧
      ∀ᶠ w in 𝓝 (z,t), w.1 ∈ sectionSpace Ω → τ (along w) = -w.2 := by
  have ht : ray (along (z,t)) (-t) = pos z := congrArg pos (along_back z t)
  obtain ⟨τ,_,hc,hu⟩ := implicit_hit (z := along (z,t)) (t := -t) h (ht ▸ hz.1)
    (by rw [ht]; exact hz.2.2.ne')
  refine ⟨τ,hc,?_⟩
  have hm : ContinuousAt (fun w : State d × ℝ => (along w,-w.2)) (z,t) :=
    along_smooth.continuous.continuousAt.prodMk continuousAt_snd.neg
  filter_upwards [hm.eventually hu] with w hw
  intro hs
  exact hw.mp (by
    change pos (along (along (w.1,w.2),-w.2)) ∈ frontier Ω
    rw [along_back]
    exact hs.1)

def sweep (p : E k → State d) (w : E k × ℝ) := along (p w.1, w.2)

variable {U : Set (E k)} {p : E k → State d} {u : E k}

theorem sweep_smooth (hp : Patch ∞ U p) (hu : u ∈ U) (t : ℝ) :
    ContDiffAt ℝ ∞ (sweep p) (u,t) :=
  along_smooth.contDiffAt.comp (u,t)
    (((hp.2.1.contDiffAt (hp.1.mem_nhds hu)).comp (u,t) contDiffAt_fst).prodMk contDiffAt_snd)

theorem sweep_inverse (h : Domain ∞ Ω) (hp : Patch ∞ U p) (hm : MapsTo p U (sectionSpace Ω))
    (hu : u ∈ U) (t : ℝ) :
    ∃ a : State d → E k × ℝ, DifferentiableAt ℝ a (sweep p (u,t)) ∧
      a ∘ sweep p =ᶠ[𝓝 (u,t)] id := by
  obtain ⟨b,hb,hb'⟩ := hp.2.2
  obtain ⟨V,hv,hbv⟩ := hb' u hu
  obtain ⟨τ,hτ,hτ'⟩ := earlier_time h (hm hu) t
  have hte := hτ'.self_of_nhds (hm hu)
  let back := fun y => along (y,τ y)
  have hc : ContDiffAt ℝ ∞ back (sweep p (u,t)) :=
    along_smooth.contDiffAt.comp _ (contDiffAt_id.prodMk hτ)
  have he : back (sweep p (u,t)) = p u := by
    change along (along (p u,t),τ (along (p u,t))) = _
    rw [show τ (along (p u,t)) = -t from hte, along_back]
  have hbv' : ContDiffAt ℝ ∞ b (back (sweep p (u,t))) := by
    rw [he]
    exact hbv.contDiffAt hv
  refine ⟨fun y => (b (back y),-τ y),((hbv'.comp _ hc).prodMk hτ.neg).differentiableAt
    (by simp),?_⟩
  have hw : ContinuousAt (fun w : E k × ℝ => (p w.1,w.2)) (u,t) :=
    ((hp.2.1.contDiffAt (hp.1.mem_nhds hu)).continuousAt.comp continuousAt_fst).prodMk
      continuousAt_snd
  filter_upwards [hw.eventually hτ',continuousAt_fst.preimage_mem_nhds (hp.1.mem_nhds hu)] with w hh hw'
  have ht : τ (along (p w.1,w.2)) = -w.2 := hh (hm hw')
  change (b (along (along (p w.1,w.2),τ (along (p w.1,w.2)))), -τ (along (p w.1,w.2))) = w
  rw [ht,along_back,hb hw',neg_neg]

def swept (Ω : Set (E d)) (p : E k → State d) (U : Set (E k)) : Set (State d) :=
  sweep p '' {w | w.1 ∈ U ∧ pos (sweep p w) ∈ Ω}

theorem swept_cover (h : Domain ∞ Ω) (hp : Patch ∞ U p) (hm : MapsTo p U (sectionSpace Ω)) :
    Covered (k+1) (phase Ω) (swept Ω p U) := by
  apply image_cover_of_retractions
  · rw [Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    have hc := pos_smooth.continuous.continuousAt.comp (sweep_smooth hp hx t).continuousAt
    filter_upwards [continuousAt_fst.preimage_mem_nhds (hp.1.mem_nhds hx),
      hc.preimage_mem_nhds (h.1.mem_nhds ht)] with w hw hw'
    exact ⟨sweep_smooth hp hw w.2,hw',(hm hw).2.1⟩
  · rintro ⟨x,t⟩ ⟨hx,_⟩
    exact sweep_inverse h hp hm hx t

theorem Covered.flow_cover (h : Domain ∞ Ω) (hs : Covered k (sectionSpace Ω) S)
    (hf : ∀ z ∈ S, First Ω z) :
    Covered (k+1) (phase Ω) (suspend Ω S) := by
  obtain ⟨U,p,hp,hsub⟩ := hs
  apply (Covered.iUnion fun i => swept_cover h (hp i).1 (hp i).2).mono
  rintro _ ⟨z,hz,t,ht,rfl⟩
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp (hsub hz)
  exact mem_iUnion.mpr ⟨i,(u,t),⟨hu,(hf _ hz).2 t ht⟩,rfl⟩

theorem periodic_first (z : State d) (hz : z ∈ periodic Ω) : First Ω z := by
  obtain ⟨q,hq⟩ := mem_iUnion.mp hz
  exact (hq.1.2 0 (Nat.succ_pos q)).1

theorem FiniteOrder.flow_cover (hd : 2 ≤ d) (h : Domain ∞ Ω) (hf : FiniteOrder Ω) :
    Covered (2*d-2) (phase Ω) (periodicFlow Ω) := by
  rw [show 2*d-2 = 2*d-3+1 by omega]
  exact (hf.section_cover h).flow_cover h periodic_first

end Ivrii
