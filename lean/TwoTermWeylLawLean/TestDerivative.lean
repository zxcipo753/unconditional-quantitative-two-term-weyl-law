module

public import TwoTermWeylLawLean.VanishingJets

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Variation

/-- A directional value of a genuine ambient Fréchet derivative. This is
stronger than differentiability just along the testing line. -/
def TestD {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) (p a : E) (b : F) : Prop :=
  ∃ D : E →L[ℝ] F, HasFDerivAt f D p ∧ D a = b

namespace TestD

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {p a : E}
  {f g : E → F} {b c : F} {u : E → ℝ} {r : ℝ}

theorem of_diff (h : DifferentiableAt ℝ f p) (a : E) : TestD f p a (fderiv ℝ f p a) :=
  ⟨_,h.hasFDerivAt,rfl⟩

theorem of_C1 (h : ContDiffAt ℝ 1 f p) (a : E) : TestD f p a (fderiv ℝ f p a) :=
  of_diff (h.differentiableAt one_ne_zero) a

theorem const (p a : E) (b : F) : TestD (fun _ => b) p a 0 :=
  ⟨_,hasFDerivAt_const b p,rfl⟩

theorem fst (p a : E × F) : TestD Prod.fst p a a.1 := ⟨_,hasFDerivAt_fst,rfl⟩
theorem snd (p a : E × F) : TestD Prod.snd p a a.2 := ⟨_,hasFDerivAt_snd,rfl⟩

theorem add (h : TestD f p a b) (k : TestD g p a c) :
    TestD (fun x => f x + g x) p a (b+c) := by
  obtain ⟨_,hf,rfl⟩ := h
  obtain ⟨_,hg,rfl⟩ := k
  exact ⟨_,hf.add hg,rfl⟩

theorem sub (h : TestD f p a b) (k : TestD g p a c) :
    TestD (fun x => f x - g x) p a (b-c) := by
  obtain ⟨_,hf,rfl⟩ := h
  obtain ⟨_,hg,rfl⟩ := k
  exact ⟨_,hf.sub hg,rfl⟩

theorem smul (h : TestD u p a r) (k : TestD f p a b) :
    TestD (fun x => u x • f x) p a (u p • b + r • f p) := by
  obtain ⟨_,hu,rfl⟩ := h
  obtain ⟨_,hf,rfl⟩ := k
  exact ⟨_,hu.smul hf,rfl⟩

theorem mul {v : E → ℝ} {s : ℝ} (h : TestD u p a r) (k : TestD v p a s) :
    TestD (fun x => u x * v x) p a (r * v p + u p * s) := by
  rw [add_comm]
  exact h.smul k

theorem pow (h : TestD u p a r) (n : ℕ) :
    TestD (fun x => u x ^ n) p a ((n : ℝ) * u p ^ (n-1) * r) := by
  obtain ⟨D,hu,rfl⟩ := h
  refine ⟨_,hu.pow n,?_⟩
  change ((n : ℕ) • u p ^ (n-1)) * D a = _
  rw [nsmul_eq_mul]

theorem dot {d : ℕ} {y z : E → V d} {t w : V d} (h : TestD y p a t) (k : TestD z p a w) :
    TestD (fun x => ⟪y x,z x⟫) p a (⟪y p,w⟫ + ⟪t,z p⟫) := by
  obtain ⟨_,hy,rfl⟩ := h
  obtain ⟨_,hz,rfl⟩ := k
  exact ⟨_,hy.inner ℝ hz,rfl⟩

theorem comp {q : F → G} (h : TestD f p a b) (hq : DifferentiableAt ℝ q (f p)) :
    TestD (fun x => q (f x)) p a (fderiv ℝ q (f p) b) := by
  obtain ⟨_,hf,rfl⟩ := h
  exact ⟨_,hq.hasFDerivAt.comp p hf,rfl⟩

theorem apply_map {q : E → F →L[ℝ] G} {Q : F →L[ℝ] G}
    (h : TestD q p a Q) (k : TestD f p a b) :
    TestD (fun x => q x (f x)) p a (q p b + Q (f p)) := by
  obtain ⟨_,hq,rfl⟩ := h
  obtain ⟨_,hf,rfl⟩ := k
  exact ⟨_,hq.clm_apply hf,rfl⟩

theorem same {X : Type} [TopologicalSpace X] {π : X → E} {S : Set X} {x : X}
    (h : TestD f (π x) a b) (k : TestD g (π x) a c)
    (hx : Full π S x) (he : ∀ᶠ y in 𝓝[S] x, f (π y) = g (π y)) : b = c := by
  obtain ⟨D,hf,rfl⟩ := h
  obtain ⟨L,hg,rfl⟩ := k
  have hh := hx.banach (hf.sub hg).differentiableAt (he.mono fun _ h => sub_eq_zero.mpr h)
  rw [(hf.sub hg).fderiv,sub_eq_zero] at hh
  rw [hh]

end TestD

end Variation
end Weyl
