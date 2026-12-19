module

public import TwoTermWeylLawLean.LineCharts
public import TwoTermWeylLawLean.LocalMeasure

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)}

def ambient (d : ℕ) : Measure (Phase d) := (volume : Measure (V d)).prod volume

theorem free_cont {X : Type} [TopologicalSpace X] {b : X → Stamp d} {r : X → ℝ}
    (hb : Continuous b) (hr : Continuous r) : Continuous (fun x => free (b x) (r x)) := by
  unfold free line
  fun_prop

def Comparison (Ω : Set (V d)) (n : ℕ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set X} {z : X → State d} {b : X → Stamp d} {r : X → ℝ},
    MeasurableSet S → Continuous z → Continuous b → Continuous r →
    (∀ x ∈ S, 0 < r x ∧ Prefix Ω (z x) n (b x)) →
    InjOn (fun x => free (b x) (r x)) S →
    ambient d ((fun x => phase (z x) (r x)) '' S) ≤
      ambient d ((fun x => free (b x) (r x)) '' S)

theorem comparison_step {n : ℕ} (hΩ : Domain Ω) (ih : Comparison Ω n)
    {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set X} {z : X → State d} {a b : X → Stamp d} {r : X → ℝ}
    (hs : MeasurableSet S) (hz : Continuous z) (ha : Continuous a)
    (hb : Continuous b) (hr : Continuous r)
    (hp : ∀ x ∈ S, 0 < r x ∧ Prefix Ω (z x) n (a x) ∧ Leg Ω (a x) (b x))
    (hj : InjOn (fun x => free (b x) (r x)) S) :
    ambient d ((fun x => phase (z x) (r x)) '' S) ≤
      ambient d ((fun x => free (b x) (r x)) '' S) := by
  let f := fun x => free (a x) (r x)
  let g := fun x => free (b x) (r x)
  let t := fun x => (b x).2 / r x
  have ht : ContinuousOn t S :=
    hb.snd.continuousOn.div hr.continuousOn fun x hx => (hp x hx).1.ne'
  have hw : ∀ x ∈ S, switches Ω (f x) (g x) (t x) :=
    fun x hx => (hp x hx).2.2.switches (hp x hx).1
  apply local_image_le _ hs (free_cont hb hr) hj
  intro x hx
  obtain ⟨F,hF⟩ := line_chart hΩ (free_cont ha hr) ht hw hx
  obtain ⟨G,hG⟩ := line_chart hΩ (free_cont hb hr) ht (fun y hy => (hw y hy).symm hΩ) hx
  let U := {y ∈ S | F (f y) = g y ∧ G (g y) = f y ∧
    DifferentiableAt ℝ G (g y) ∧ |(fderiv ℝ G (g y)).det| = 1}
  have hU : U ∈ 𝓝[S] x := by
    filter_upwards [self_mem_nhdsWithin,hF,hG] with y hy hf hg
    exact ⟨hy,hf.1,hg⟩
  refine ⟨U,hU,?_⟩
  intro D hd hm
  have hds : D ⊆ S := fun _ hy => (hd hy).1
  have hfi : InjOn f D := by
    intro y hy w hw he
    apply hj (hds hy) (hds hw)
    exact (hd hy).2.1.symm.trans ((congrArg F he).trans (hd hw).2.1)
  refine (ih hm hz ha hr (fun y hy =>
    ⟨(hp y (hds hy)).1,(hp y (hds hy)).2.1⟩) hfi).trans ?_
  have hg : MeasurableSet (g '' D) :=
    hm.image_of_continuousOn_injOn (free_cont hb hr).continuousOn (hj.mono hds)
  have he : f '' D = G '' (g '' D) := by
    rw [image_image]
    exact Set.EqOn.image_eq (fun _ hy => (hd hy).2.2.1.symm)
  change ambient d (f '' D) ≤ ambient d (g '' D)
  rw [he]
  refine (area_le hg (C := 1) (F := G) ?_).trans (by simp [ambient])
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨(hd hy).2.2.2.1,by rw [(hd hy).2.2.2.2]; simp⟩

/-- The terminal free-line map only needs to be injective on the
piece under consideration. There is no requirement to continue a
prefix past its last hit. -/
theorem prefix_volume (hΩ : Domain Ω) (n : ℕ) : Comparison Ω n := by
  induction n with
  | zero =>
    intro X _ _ _ _ S z b r _ _ _ _ hp _
    apply le_of_eq
    congr 1
    apply Set.EqOn.image_eq
    intro x hx
    obtain ⟨_,he⟩ := (hp x hx).2
    simp [he,free,phase,line]
  | succ n ih =>
    intro X _ _ _ _ S z b r hs hz hb hr hp hj
    have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
    let T := {p : X × Stamp d | p.1 ∈ S ∧ Prefix Ω (z p.1) n p.2 ∧ Leg Ω p.2 (b p.1)}
    have hT : MeasurableSet T :=
      (measurable_fst hs).inter
        ((((hz.comp continuous_fst).prodMk continuous_snd).measurable
          (prefix_measurable hΩ.2.2.1 n)).inter
        ((continuous_snd.prodMk (hb.comp continuous_fst)).measurable (leg_measurable hΩ.2.2.1)))
    have hproj : Prod.fst '' T = S := by
      ext x
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact hp.1
      · intro hx
        obtain ⟨a,ha,hl⟩ := (hp x hx).2
        exact ⟨(x,a),⟨hx,ha,hl⟩,rfl⟩
    have hji : InjOn (fun p : X × Stamp d => free (b p.1) (r p.1)) T := by
      rintro ⟨x,a⟩ hxa ⟨y,c⟩ hyc he
      have hxy : x = y := hj hxa.1 hyc.1 he
      subst y
      exact Prod.ext rfl (hxa.2.1.deterministic hyc.2.1 hΩ.2.2.1)
    rw [← hproj,image_image,image_image]
    exact comparison_step hΩ ih hT (hz.comp continuous_fst) continuous_snd
      (hb.comp continuous_fst) (hr.comp continuous_fst)
      (fun p h => ⟨(hp p.1 h.1).1,h.2⟩) hji

end Impact
end Weyl
