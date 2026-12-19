module

public import TwoTermWeylLawLean.JetSequenceRing

@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Weyl.Jet.Infinite

variable {d k : ℕ}

def component (f : ℕ → V k → V d) (hf : ∀ n, ContDiff ℝ ∞ (f n)) (i : Fin d) :
    smooth k := ⟨fun n x => f n x i,fun n => contDiff_euclidean.mp (hf n) i⟩

theorem component_D (f : ℕ → V k → V d) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (i : Fin d) (a : Fin k) (n : ℕ) (x : V k) :
    (delta a (component f hf i)).val n x = fderiv ℝ (f n) x (axis a) i := by
  let p : V d →L[ℝ] ℝ := EuclideanSpace.proj i
  change fderiv ℝ (p ∘ f n) x (axis a) = _
  rw [(p.hasFDerivAt.comp x ((hf n).differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

def sample (n : ℕ) (x : V k) : smooth k →+* ℝ where
  toFun f := f.val n x
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

set_option synthInstance.maxHeartbeats 120000 in
theorem sum_dot (F G : Fin d → smooth k) (n : ℕ) (x : V k) (y z : V d)
    (hF : ∀ i, (F i).val n x = y i) (hG : ∀ i, (G i).val n x = z i) :
    (∑ i, F i * G i : smooth k).val n x = ⟪y,z⟫ := by
  change sample n x (∑ i, F i * G i) = _
  rw [map_sum,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (F i).val n x * (G i).val n x = _
  rw [hF,hG,Real.inner_apply,mul_comm]

theorem scalar_eq (f g : smooth k)
    (h : ∀ j, ∀ᶠ n in atTop, same j (f.val n) (g.val n)) :
    series k f = series k g := by
  apply flat_of_match
  intro j
  exact (h j).mono fun n hn => ⟨(reg f n).contDiffAt,(reg g n).contDiffAt,hn⟩

theorem coordinate_eq (f g : smooth k) {F G : ℕ → V k → V d}
    (hF : ∀ n, ContDiff ℝ ∞ (F n)) (hG : ∀ n, ContDiff ℝ ∞ (G n))
    (i : Fin d) (hf : ∀ n x, f.val n x = F n x i) (hg : ∀ n x, g.val n x = G n x i)
    (h : ∀ j, ∀ᶠ n in atTop, same j (F n) (G n)) :
    series k f = series k g := by
  apply flat_of_match
  intro j
  filter_upwards [h j] with n hn
  rw [funext (hf n),funext (hg n)]
  exact (show Match j (F n) (G n) from ⟨(hF n).contDiffAt,(hG n).contDiffAt,hn⟩).map
    (A := EuclideanSpace.proj i) (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt

def ofSeqHom : (ℕ → ℝ) →+* ℝ* where
  toFun := Hyperreal.ofSeq
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem seq_zero (x : ℕ → ℝ) : ofSeqHom x = 0 ↔ ∀ᶠ n in hyperfilter ℕ, x n = 0 :=
  Germ.coe_eq

/-- Independence is transferred at the center over the *whole* coefficient
field, not only for variations with constant real coefficients. -/
theorem joint_limit {P U : ℕ → Lines d → V d} (hp : ∀ n, ContDiff ℝ ∞ (P n))
    (hu : ∀ n, ContDiff ℝ ∞ (U n))
    (hj : ∀ n, Joint (fderiv ℝ (P n) 0) (fderiv ℝ (U n) 0))
    (x : Fin (2*(d-1)) → ℝ*)
    (h₁ : ∀ i, ∑ a, x a * center _ (delta a (component P hp i)) = 0)
    (h₂ : ∀ i, ∑ a, x a * center _ (delta a (component U hu i)) = 0) :
    x = 0 := by
  choose w hw using fun a => Hyperreal.ofSeq_surjective (x a)
  let z : ℕ → Lines d := fun n => WithLp.toLp 2 (fun a => w a n)
  have transfer {F : ℕ → Lines d → V d} (hf : ∀ n, ContDiff ℝ ∞ (F n))
      (h : ∀ i, ∑ a, x a * center _ (delta a (component F hf i)) = 0) :
      ∀ᶠ n in hyperfilter ℕ, fderiv ℝ (F n) 0 (z n) = 0 := by
    have hh (i : Fin d) : ∀ᶠ n in hyperfilter ℕ, fderiv ℝ (F n) 0 (z n) i = 0 := by
      apply (seq_zero _).mp
      have he : (fun n => fderiv ℝ (F n) 0 (z n) i) =
          ∑ a, w a * (fun n => (delta a (component F hf i)).val n 0) := by
        funext n
        change EuclideanSpace.proj i (fderiv ℝ (F n) 0 (z n)) = _
        rw [← axis_expansion (z n),map_sum,map_sum,Finset.sum_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul,map_smul,Pi.mul_apply,component_D]
        rfl
      rw [he,map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (h i)
      rw [map_mul,← hw a]
      rfl
    filter_upwards [eventually_all.mpr hh] with n hn
    ext i
    exact hn i
  funext a
  rw [← hw a]
  exact (seq_zero (w a)).mpr (by
    filter_upwards [transfer hp h₁,transfer hu h₂] with n hn hm
    exact congrArg (fun v : Lines d => v a) (hj n (z n) hn hm))

end Weyl.Jet.Infinite
