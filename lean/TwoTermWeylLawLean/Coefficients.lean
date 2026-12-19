module

public import TwoTermWeylLawLean.Powers

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d : ℕ} {Ω : Set (V d)} {N N' : ℝ → ℝ} {A B A' B' c : ℝ}

theorem Law.add (h : Law Ω N A B) (g : Law Ω N' A' B') :
    Law Ω (fun t => N t + N' t) (A + A') (B + B') := by
  refine (Asymptotics.IsLittleO.add h g).congr' (Eventually.of_forall fun t => ?_)
    (EventuallyEq.refl ..)
  unfold remainder
  ring

theorem Law.subtract (h : Law Ω N A B) (g : Law Ω N' A' B') :
    Law Ω (fun t => N t - N' t) (A - A') (B - B') := by
  refine (Asymptotics.IsLittleO.sub h g).congr' (Eventually.of_forall fun t => ?_)
    (EventuallyEq.refl ..)
  unfold remainder
  ring

theorem Law.rescale (h : Law Ω N A B) (hc : 0 < c) :
    Law Ω (fun t => N (t / c)) (A / c ^ d) (B / c ^ (d-1)) := by
  have ht : Tendsto (fun t : ℝ => t / c) atTop atTop := by
    simpa only [div_eq_mul_inv,id_eq] using Tendsto.atTop_mul_const (inv_pos.mpr hc)
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have h' := Asymptotics.IsLittleO.comp_tendsto h ht
  apply Asymptotics.IsLittleO.of_const_mul_right (c := (c ^ (d-1))⁻¹)
  refine h'.congr' (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
  · simp only [Function.comp_apply,remainder,div_pow]
    ring
  · simp only [Function.comp_apply,div_pow]
    ring

theorem diffChoose_zero (n : ℕ) : diffChoose n 0 = 1 := by simp [diffChoose]

theorem diffChoose_pascal (n k : ℕ) :
    diffChoose (n+1) (k+1) = diffChoose n (k+1) + diffChoose n k := by
  cases k with
  | zero => simp [diffChoose]
  | succ k =>
    simp only [diffChoose,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
      Nat.choose_succ_succ, Nat.cast_add]
    ring

/-- After harmonic modes have been removed the exact part in degree p+1
has the positive co-closed count in degree p. -/
theorem coclosed_laws (hd : 2 ≤ d) (w : Wall) (H C : ℕ → ℝ → ℝ)
    (h0 : H 0 = C 0)
    (hs : ∀ p < d, ∀ t, H (p+1) t = C (p+1) t + C p t)
    (hh : ∀ p ≤ d, Law Ω (H p) (Nat.choose d p * a d)
      (w.sign * diffChoose (d-1) p * b d)) :
    ∀ p ≤ d, Law Ω (C p) (Nat.choose (d-1) p * a d)
      (w.sign * diffChoose (d-2) p * b d) := by
  intro p hp
  induction p with
  | zero =>
    simpa only [h0,diffChoose_zero,Nat.choose_zero_right] using hh 0 (Nat.zero_le _)
  | succ p ih =>
    have h := (hh (p+1) hp).subtract (ih (by omega))
    have he : (fun t => H (p+1) t - C p t) = C (p+1) := by
      funext t
      rw [hs p hp,add_sub_cancel_right]
    have hc : Nat.choose d (p+1) = Nat.choose (d-1) p + Nat.choose (d-1) (p+1) := by
      simpa only [Nat.succ_eq_add_one,show d-1+1 = d by omega] using Nat.choose_succ_succ (d-1) p
    have hb : diffChoose (d-1) (p+1) = diffChoose (d-2) (p+1) + diffChoose (d-2) p := by
      simpa only [show d-2+1 = d-1 by omega] using diffChoose_pascal (d-2) p
    rw [he,hc,hb,Nat.cast_add] at h
    convert h using 1 <;> ring

theorem modeDims_map {F G : Type} {mode : ℝ → F → Prop} {mode' : ℝ → G → Prop}
    {ip : F → F → ℂ} {ip' : G → G → ℂ} (f : F → G)
    (hf : ∀ s u, mode s u → mode' s (f u)) (hi : ∀ u v, ip' (f u) (f v) = ip u v)
    (c : Cut) (E : ℝ) :
    modeDims mode ip c E ⊆ modeDims mode' ip' c E := by
  rintro n ⟨u,s,hs,h⟩
  refine ⟨f ∘ u,s,fun i => ⟨(hs i).1,(hs i).2.1,hf _ _ (hs i).2.2⟩,?_⟩
  intro i j
  exact (hi _ _).trans (h i j)

end Weyl
