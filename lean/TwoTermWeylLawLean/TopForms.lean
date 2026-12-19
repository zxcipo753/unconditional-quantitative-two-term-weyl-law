module

public import TwoTermWeylLawLean.ClampedFourier

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Hodge

variable {n d : ℕ} {Ω : Set (V d)} {w : Wall} {s : ℝ}

/-- Contracting a top form against all but one coordinate leaves just one
term in the codifferential. -/
theorem top_first {u : Form (n+1) (n+1)} {x : V (n+1)}
    (h : coclosedAt (n+1) u x) {J : Fin (n+1) → Fin (n+1)}
    (hJ : Function.Surjective J) :
    partialAt (J 0) (component u (axis ∘ J)) x = 0 := by
  let v := axis ∘ J
  rw [coclosedAt] at h
  specialize h (Fin.tail v)
  rw [codiff,neg_eq_zero,Finset.sum_eq_single_of_mem (J 0) (Finset.mem_univ _)] at h
  · have he : Fin.cons (axis (J 0)) (Fin.tail v) = v := Fin.cons_self_tail v
    rw [he] at h
    exact h
  · intro i _ hi
    obtain ⟨j,rfl⟩ := hJ i
    have hj : j ≠ 0 := fun he => hi (congrArg J he)
    have hz : component u (Fin.cons (axis (J j)) (Fin.tail v)) = 0 := by
      funext y
      apply (u y).map_eq_zero_of_eq _ _ hj
      cases j using Fin.cases with
      | zero => exact (hj rfl).elim
      | succ j => simp [v,Fin.tail]
    rw [hz]
    simp

theorem top_partial {u : Form (n+1) (n+1)} {x : V (n+1)}
    (h : coclosedAt (n+1) u x) (I : Fin (n+1) → Fin (n+1)) (i : Fin (n+1)) :
    partialAt i (component u (axis ∘ I)) x = 0 := by
  by_cases hi : Function.Injective I
  · have hs := Finite.surjective_of_injective hi
    obtain ⟨j,rfl⟩ := hs i
    by_cases hj : 0 = j
    · rw [← hj]
      exact top_first h hs
    have hh := top_first h (hs.comp (Equiv.swap 0 j).surjective)
    have he : component u (axis ∘ (I ∘ Equiv.swap 0 j)) = -component u (axis ∘ I) := by
      funext y
      exact (u y).toAlternatingMap.map_swap (axis ∘ I) hj
    rw [he,Function.comp_apply,Equiv.swap_apply_left,partialAt,fderiv_neg] at hh
    exact neg_eq_zero.mp hh
  have hz : component u (axis ∘ I) = 0 := by
    funext y
    exact (u y).toAlternatingMap.map_eq_zero_of_not_injective _ fun h' =>
      hi (Function.Injective.of_comp h')
  simp [hz,partialAt]

theorem top_zero (ho : IsOpen Ω) (hs : 0 < s)
    {u : Form d d} (hu : hodgeMode Ω w true s u) (I : Fin d → Fin d)
    (x : V d) (hx : x ∈ Ω) : component u (axis ∘ I) x = 0 := by
  let v := axis ∘ I
  have hl : lap (component u v) x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    suffices partialAt i (partialAt i (component u v)) x = 0 by
      have he := Clamped.deriv_succ (hu.1 v) (m := 1) (fun _ => i)
      have hh := congrFun he x
      simp only [Clamped.deriv,coordJet,iteratedFDeriv_one_apply,Fin.init] at hh
      exact hh.trans this
    have he : partialAt i (component u v) =ᶠ[𝓝 x] 0 := by
      filter_upwards [ho.eventually_mem hx] with y hy
      cases d with
      | zero => exact Fin.elim0 i
      | succ n => exact top_partial ((hu.2.1 y hy).2 rfl) I i
    rw [partialAt,he.fderiv_eq]
    simp
  have hp := (hu.2.1 x hx).1 v
  rw [hl,neg_zero] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (Complex.ofReal_ne_zero.mpr hs.ne')

theorem top_dim (ho : IsOpen Ω) (w : Wall) (c : Cut) (E : ℝ) :
    modeDims (hodgeMode (p := d) Ω w true) (formPair Ω) c E = {0} := by
  ext n
  constructor
  · rintro ⟨u,s,hu,he⟩
    by_contra hn
    have h : 0 < n := Nat.pos_of_ne_zero hn
    let i : Fin n := ⟨0,h⟩
    have hz : formPair Ω (u i) (u i) = 0 := by
      unfold formPair
      rw [Finset.sum_eq_zero,zero_div]
      intro I _
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem ho.measurableSet (μ := volume)] with x hx
      rw [top_zero ho (hu i).1 (hu i).2.2 I x hx,zero_mul]
      rfl
    simpa [hz] using he i i
  · rintro (rfl : n = 0)
    exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem coclosed_top (hΩ : Domain Ω) (w : Wall) :
    PositiveLaw Ω (hodgeMode (p := d) Ω w true) (formPair Ω) 1
      (Nat.choose (d-1) d * a d) (w.sign * diffChoose (d-2) d * b d) := by
  intro c
  simp_rw [top_dim hΩ.2.2.1]
  have hd := hΩ.1
  refine ⟨fun _ => bddAbove_singleton,?_⟩
  have h : diffChoose (d-2) d = 0 := by
    simp [diffChoose,show d ≠ 0 by omega,Nat.choose_eq_zero_of_lt (show d-2 < d by omega),
      Nat.choose_eq_zero_of_lt (show d-2 < d-1 by omega)]
  simp only [Law,h,Nat.choose_eq_zero_of_lt (show d-1 < d by omega),Nat.cast_zero,
    mul_zero,zero_mul,csSup_singleton]
  unfold remainder
  simp only [zero_mul,sub_zero]
  exact isLittleO_zero _ _

end Weyl.Hodge
