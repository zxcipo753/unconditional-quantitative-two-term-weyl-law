module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.ScaleTaylor

/-! # Transfer of the polynomial intermediate value property to ultrapowers -/
@[expose] public section
noncomputable section
open Polynomial Filter Set
namespace Ivrii.AppendixA.Diff
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {ι : Type} (U : Ultrafilter ι)
local notation "G" => Germ (U : Filter ι) K

theorem real_cross : CrossRoot ℝ := by
  intro p x y hxy
  have he : (0 : ℝ) ∈ Set.uIcc (p.eval x) (p.eval y) := by
    rcases mul_neg_iff.mp hxy with (⟨hx,hy⟩|⟨hx,hy⟩)
    · exact Set.mem_uIcc.mpr (Or.inr ⟨hy.le,hx.le⟩)
    exact Set.mem_uIcc.mpr (Or.inl ⟨hx.le,hy.le⟩)
  obtain ⟨z,hz,h0⟩ := intermediate_value_uIcc (f := fun z => p.eval z) (a := x) (b := y)
    p.continuous.continuousOn he
  refine ⟨z,?_,h0⟩
  rcases Set.mem_uIcc.mp hz with (⟨h1,h2⟩|⟨h1,h2⟩)
  · rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr h2),abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
  linarith

variable (K) in
def ultra : (ι → K) →+* G := Germ.coeRingHom _

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem ultra_surj : Function.Surjective (ultra K U) :=
  fun x => Germ.inductionOn x fun f => ⟨f,rfl⟩

omit [IsStrictOrderedRing K] in
theorem ultra_cross (h : CrossRoot K) : CrossRoot G := by
  intro p x y
  obtain ⟨q,rfl⟩ := Polynomial.map_surjective _ (ultra_surj U (K := K)) p
  obtain ⟨a,rfl⟩ := ultra_surj U x
  obtain ⟨b,rfl⟩ := ultra_surj U y
  rw [eval_map_apply,eval_map_apply,← map_mul]
  intro hh
  have ht : ∀ᶠ i in (U : Filter ι), (q.eval a) i * (q.eval b) i < 0 :=
    Germ.coe_lt.mp hh
  have hv (f : ι → K) (i : ι) :
      (q.map (Pi.evalRingHom (fun _ : ι => K) i)).eval (f i) = (q.eval f) i :=
    eval_map_apply (p := q) (Pi.evalRingHom (fun _ : ι => K) i) f
  have ex (i : ι) : ∃ z, (q.eval a) i * (q.eval b) i < 0 →
      |z-a i| ≤ |b i-a i| ∧ (q.map (Pi.evalRingHom (fun _ : ι => K) i)).eval z = 0 := by
    by_cases hi : (q.eval a) i * (q.eval b) i < 0
    · obtain ⟨z,hz⟩ := h (q.map (Pi.evalRingHom (fun _ : ι => K) i)) (a i) (b i)
        (by rw [hv,hv]; exact hi)
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun hh => (hi hh).elim⟩
  choose c hc using ex
  refine ⟨ultra K U c,?_,?_⟩
  · exact Germ.coe_le.mpr (ht.mono fun i hi => (hc i hi).1)
  rw [eval_map_apply]
  exact Germ.coe_eq.mpr (ht.mono fun i hi => (hv c i).symm.trans (hc i hi).2)

end Ivrii.AppendixA.Diff
