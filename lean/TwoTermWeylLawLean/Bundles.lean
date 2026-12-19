module

public import TwoTermWeylLawLean.PrefixVolume
public import TwoTermWeylLawLean.VelocityCone

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

abbrev Entry (d : ℕ) := (State d × Stamp d) × ℝ

variable {d : ℕ} {Ω : Set (V d)} {n : ℕ} {H : Set (Stamp d)}

def bundle (Ω : Set (V d)) (n : ℕ) (H : Set (Stamp d)) : Set (Entry d) :=
  {p | Prefix Ω p.1.1 (n+1) p.1.2 ∧ p.1.2 ∈ H ∧ p.2 ∈ Ioo 0 1}

def source (p : Entry d) := phase p.1.1 p.2
def terminal (p : Entry d) := free p.1.2 p.2

theorem bundle_measurable (ho : IsOpen Ω) (n : ℕ) (hm : MeasurableSet H) :
    MeasurableSet (bundle Ω n H) :=
  (measurable_fst (prefix_measurable ho (n+1))).inter
    (((measurable_snd.comp measurable_fst) hm).inter (measurable_snd measurableSet_Ioo))

theorem filtered_measurable (ho : IsOpen Ω) (n : ℕ) (hm : MeasurableSet H) :
    MeasurableSet (liftTo Ω n H) := by
  have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
  let A := {p : State d × Stamp d | Prefix Ω p.1 (n+1) p.2 ∧ p.2 ∈ H}
  have hA : MeasurableSet A := (prefix_measurable ho (n+1)).inter (measurable_snd hm)
  have hj : InjOn Prod.fst A := by
    rintro ⟨z,a⟩ ha ⟨w,b⟩ hb he
    change z = w at he
    subst w
    exact Prod.ext rfl (ha.1.deterministic hb.1 ho)
  convert hA.image_of_continuousOn_injOn continuous_fst.continuousOn hj using 1
  ext z
  exact ⟨fun ⟨a,ha,hp⟩ => ⟨(z,a),⟨hp,ha⟩,rfl⟩,by
    rintro ⟨⟨z,a⟩,⟨hp,ha⟩,rfl⟩; exact ⟨a,ha,hp⟩⟩

theorem source_null (ho : IsOpen Ω) (hm : MeasurableSet H)
    (h : ambient d (source '' bundle Ω n H) = 0) :
    liouville Ω (liftTo Ω n H) = 0 := by
  apply cone_null (filtered_measurable ho n hm) h
  rintro z ⟨b,hb,hp⟩ r hr h₁
  exact ⟨((z,b),r),⟨hp,hb,hr,h₁⟩,rfl⟩

theorem norm_speed (p : Entry d) (hr : 0 ≤ p.2) : ‖(terminal p).2‖ = p.2 := by
  simp [terminal,free,norm_smul,abs_of_nonneg hr]

theorem recover_entry {p q : Entry d} {m : ℕ} {K : Set (Stamp d)}
    (ho : IsOpen Ω) (hp : p ∈ bundle Ω n H) (hq : q ∈ bundle Ω m K)
    (hv : p.1.2.1.2 = q.1.2.1.2) (hy : p.1.2.1.1 = q.1.2.1.1)
    (ht : p.1.2.2 = q.1.2.2) (hr : p.2 = q.2) : n = m ∧ p = q := by
  have hb : p.1.2 = q.1.2 := Prod.ext (Prod.ext hy hv) ht
  have h₁ := hp.1
  rw [hb] at h₁
  obtain ⟨hn,hz⟩ := h₁.recover hq.1 ho
  exact ⟨Nat.succ.inj hn,Prod.ext (Prod.ext hz hb) hr⟩

theorem terminal_cont (d : ℕ) : Continuous (terminal (d := d)) :=
  free_cont (continuous_snd.comp continuous_fst) continuous_snd

theorem terminal_local (hΩ : Domain Ω) {x : Entry d} (hx : x ∈ bundle Ω n H) :
    ∃ U ∈ 𝓝[bundle Ω n H] x, U ⊆ bundle Ω n H ∧ InjOn terminal U := by
  let S := bundle Ω n H
  let t := fun p : Entry d => p.1.2.2 / p.2
  have ht : ContinuousOn t S := (show Continuous (fun p : Entry d => p.1.2.2) by
    fun_prop).continuousOn.div continuous_snd.continuousOn fun _ h => h.2.2.1.ne'
  have hm : ∀ p ∈ S, meets Ω (terminal p) (t p) := by
    intro p hp
    obtain ⟨a,_,hl⟩ := hp.1
    exact ((hl.switches hp.2.2.1).symm hΩ).1
  obtain ⟨l,hl⟩ := root_chart hΩ (terminal_cont _) ht hm hx
  let U := {p ∈ S | l (terminal p) = t p}
  refine ⟨U,inter_mem self_mem_nhdsWithin (hl.mono fun _ hy => hy.1),sep_subset _ _,?_⟩
  intro p hp q hq he
  have hr : p.2 = q.2 := by
    rw [← norm_speed p hp.1.2.2.1.le,he,norm_speed q hq.1.2.2.1.le]
  have hv : p.1.2.1.2 = q.1.2.1.2 := by
    have hv' : p.2 • p.1.2.1.2.val = q.2 • q.1.2.1.2.val := congrArg Prod.snd he
    rw [hr] at hv'
    exact Subtype.ext (smul_right_injective _ hq.1.2.2.1.ne' hv')
  have hh : t p = t q := hp.2.symm.trans ((congrArg l he).trans hq.2)
  have ht' : p.1.2.2 = q.1.2.2 := by
    unfold t at hh
    rw [hr] at hh
    exact (div_left_inj₀ hq.1.2.2.1.ne').mp hh
  have hy : p.1.2.1.1 = q.1.2.1.1 := by
    have h₁ : line p.1.2 0 = line q.1.2 0 := congrArg Prod.fst he
    rw [line,line,hv,ht'] at h₁
    exact add_right_cancel h₁
  exact (recover_entry hΩ.2.2.1 hp.1 hq.1 hv hy ht' hr).2

theorem terminal_piece (hΩ : Domain Ω) (hm : MeasurableSet H)
    {x : Entry d} (hx : x ∈ bundle Ω n H) :
    ∃ U ∈ 𝓝[bundle Ω n H] x, U ⊆ bundle Ω n H ∧ MeasurableSet U ∧ InjOn terminal U := by
  obtain ⟨V,hV,_,hj⟩ := terminal_local hΩ hx
  obtain ⟨W,hW,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
  exact ⟨interior W ∩ bundle Ω n H,
    by rw [inter_comm]; exact inter_mem_nhdsWithin _ (interior_mem_nhds.mpr hW),
    inter_subset_right,isOpen_interior.measurableSet.inter (bundle_measurable hΩ.2.2.1 n hm),
    hj.mono ((inter_subset_inter interior_subset (Subset.refl _)).trans hs)⟩

theorem bundle_volume (hΩ : Domain Ω) {D : Set (Entry d)} (hm : MeasurableSet D)
    (hs : D ⊆ bundle Ω n H) (hj : InjOn terminal D) :
    ambient d (source '' D) ≤ ambient d (terminal '' D) := by
  have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
  exact prefix_volume hΩ (n+1) hm (continuous_fst.comp continuous_fst)
    (continuous_snd.comp continuous_fst) continuous_snd
    (fun _ h => ⟨(hs h).2.2.1,(hs h).1⟩) hj

end Impact
end Weyl
