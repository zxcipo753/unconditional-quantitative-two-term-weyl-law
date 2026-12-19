module

public import TwoTermWeylLawLean.TriangleCurvature
public import TwoTermWeylLawLean.TestDerivative

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Triangle

open Variation

variable {d : ℕ} {Ω : Set (V d)} {p a : Phase d} {F : Phase d → Frame d} {s : Frame d}

def Fits (Ω : Set (V d)) (F : Phase d → Frame d) (p : Phase d) : Prop :=
  Ray Ω (F p) ∧ (F p).v = p.2 ∧ (F p).A = p.1 + (F p).l • (F p).v

structure Vary (F : Phase d → Frame d) (p a : Phase d) (s : Frame d) : Prop where
  A : TestD (fun x => (F x).A) p a s.A
  B : TestD (fun x => (F x).B) p a s.B
  C : TestD (fun x => (F x).C) p a s.C
  v : TestD (fun x => (F x).v) p a s.v
  u : TestD (fun x => (F x).u) p a s.u
  w : TestD (fun x => (F x).w) p a s.w
  l : TestD (fun x => (F x).l) p a s.l
  f : TestD (fun x => (F x).f) p a s.f
  g : TestD (fun x => (F x).g) p a s.g
  h : TestD (fun x => (F x).h) p a s.h

def Chart (F : Phase d → Frame d) (p : Phase d) : Prop :=
  ∀ a, ∃ s, Vary F p a s

theorem chart_of_smooth
    (hA : ContDiffAt ℝ 1 (fun x => (F x).A) p)
    (hB : ContDiffAt ℝ 1 (fun x => (F x).B) p)
    (hC : ContDiffAt ℝ 1 (fun x => (F x).C) p)
    (hv : ContDiffAt ℝ 1 (fun x => (F x).v) p)
    (hu : ContDiffAt ℝ 1 (fun x => (F x).u) p)
    (hw : ContDiffAt ℝ 1 (fun x => (F x).w) p)
    (hl : ContDiffAt ℝ 1 (fun x => (F x).l) p)
    (hf : ContDiffAt ℝ 1 (fun x => (F x).f) p)
    (hg : ContDiffAt ℝ 1 (fun x => (F x).g) p)
    (hh : ContDiffAt ℝ 1 (fun x => (F x).h) p) :
    ∀ᶠ z in 𝓝 p, Chart F z := by
  filter_upwards [hA.eventually (by simp),hB.eventually (by simp),hC.eventually (by simp),
    hv.eventually (by simp),hu.eventually (by simp),hw.eventually (by simp),
    hl.eventually (by simp),hf.eventually (by simp),hg.eventually (by simp),
    hh.eventually (by simp)] with z A B C v u w l f g h
  intro b
  refine ⟨⟨_,_,_,_,_,_,_,_,_,_⟩,TestD.of_C1 A b,TestD.of_C1 B b,TestD.of_C1 C b,
    TestD.of_C1 v b,TestD.of_C1 u b,TestD.of_C1 w b,TestD.of_C1 l b,
    TestD.of_C1 f b,TestD.of_C1 g b,TestD.of_C1 h b⟩

theorem test_reflect {P U : Phase d → V d} {b c : V d}
    (hΩ : Domain Ω) (hy : P p ∈ frontier Ω) (hP : TestD P p a b) (hU : TestD U p a c) :
    TestD (fun x => mirror (normal Ω (P x)) (U x)) p a
      (mirror (normal Ω (P p)) c - impulse Ω (P p) (U p) b) := by
  have hn := hP.comp ((normal_C1 hΩ hy).differentiableAt one_ne_zero)
  have hd := hU.sub (((TestD.const p a (2 : ℝ)).mul (hU.dot hn)).smul hn)
  change TestD (fun x => reflect (normal Ω (P x)) (U x)) p a
    (reflect (normal Ω (P p)) c - impulse Ω (P p) (U p) b)
  unfold reflect impulse
  convert hd using 1
  module

variable {X : Type} [TopologicalSpace X] {π : X → Phase d} {S : Set X} {x : X}

theorem test_wall {P : Phase d → V d} {b : V d} (hΩ : Domain Ω)
    (hx : x ∈ S) (h : Full π S x) (hP : TestD P (π x) a b)
    (he : ∀ᶠ y in 𝓝[S] x, P (π y) ∈ frontier Ω) :
    ⟪normal Ω (P (π x)),b⟫ = 0 := by
  have hd := (hΩ.2.2.2.2 _ (he.self_of_nhdsWithin hx)).differentiableAt (by simp)
  rw [normal_eval,neg_eq_zero]
  exact (hP.comp hd).same (TestD.const _ _ 0) h (he.mono fun _ hy => sd_boundary hy)

theorem test_speed {U V' : Phase d → V d} {b c : V d}
    (h : Full π S x) (hU : TestD U (π x) a b) (hV : TestD V' (π x) a c)
    (he : ∀ᶠ y in 𝓝[S] x, ⟪U (π y),U (π y)⟫ = ⟪V' (π y),V' (π y)⟫) :
    ⟪b,U (π x)⟫ = ⟪c,V' (π x)⟫ := by
  have ht := (hU.dot hU).same (hV.dot hV) h he
  rw [real_inner_comm b (U (π x)),real_inner_comm c (V' (π x))] at ht
  linarith

end Triangle
end Weyl
