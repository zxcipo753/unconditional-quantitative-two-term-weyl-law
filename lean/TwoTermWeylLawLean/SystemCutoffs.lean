module

public import TwoTermWeylLawLean.Cutoffs
public import TwoTermWeylLawLean.TopForms

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexConjugate

namespace Weyl

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

variable {F : Type} {A B speed : ℝ} {m : ℕ}

theorem transfer_count_law {N : Cut → ℝ → ℝ} (ho : CutOrdered N)
    (h : Law Ω (N .closed) A B) (c : Cut) : Law Ω (N c) A B := by
  let P := fun t : ℝ => A * vol Ω * t ^ d + B * surf Ω * t ^ (d-1)
  have hh : (fun t => N .closed t - P t) =o[atTop] (fun t : ℝ => t^(d-1)) := by
    simp only [P,sub_add_eq_sub_sub]
    exact h
  have ht := ho.transfer (by unfold P; fun_prop) (by fun_prop) hh c
  simp only [P,sub_add_eq_sub_sub] at ht
  exact ht

theorem cut_weaken {c c' : Cut} {E E' x : ℝ} (h : c.test x E)
    (he : E < E' ∨ (E ≤ E' ∧ c' = .closed)) : c'.test x E' := by
  have hh : x ≤ E := by cases c; exact h; exact le_of_lt h
  rcases he with he|⟨he,rfl⟩
  · cases c'
    · exact hh.trans he.le
    · exact hh.trans_lt he
  · exact hh.trans he

theorem variational_iff_closed [AddCommGroup F] [Module ℂ F]
    {P : F → Prop} {M Q : F → ℝ} (hm : 1 ≤ m) :
    Variational Ω P M Q m A B ↔
      (∀ E, BddAbove (dimensions P M Q .closed E)) ∧
      Law Ω (fun t => (sSup (dimensions P M Q .closed (t^(2*m))) : ℕ)) A B := by
  refine ⟨fun h => h .closed,?_⟩
  rintro ⟨hb,hl⟩
  have hsub (c c' : Cut) (E E' : ℝ) (he : E < E' ∨ (E ≤ E' ∧ c' = .closed)) :
      dimensions P M Q c E ⊆ dimensions P M Q c' E' := by
    rintro n ⟨u,hu⟩
    refine ⟨u,fun z hz => ?_⟩
    obtain ⟨ha,hp,hq⟩ := hu z hz
    refine ⟨ha,hp,cut_weaken hq ?_⟩
    exact he.imp (fun h => mul_lt_mul_of_pos_right h hp)
      (fun h => ⟨mul_le_mul_of_nonneg_right h.1 hp.le,h.2⟩)
  have hbb (c : Cut) (E : ℝ) := (hb E).mono (hsub c .closed E E (Or.inr ⟨le_rfl,rfl⟩))
  refine fun c => ⟨hbb c,transfer_count_law
    (N := fun k t => (sSup (dimensions P M Q k (t^(2*m))) : ℕ)) ?_ hl c⟩
  intro k k' s t hs hst
  exact Nat.cast_le.mpr (csSup_le_csSup' (hbb k' _)
    (hsub k k' _ _ (Or.inl (pow_lt_pow_left₀ hst hs.le (by omega)))))

theorem positive_iff_closed {mode : ℝ → F → Prop} {ip : F → F → ℂ} (hs : 0 < speed) :
    PositiveLaw Ω mode ip speed A B ↔
      (∀ E, BddAbove (modeDims mode ip .closed E)) ∧
      Law Ω (fun t => (sSup (modeDims mode ip .closed ((t/speed)^2)) : ℕ)) A B := by
  refine ⟨fun h => h .closed,?_⟩
  rintro ⟨hb,hl⟩
  have hsub (c c' : Cut) (E E' : ℝ) (he : E < E' ∨ (E ≤ E' ∧ c' = .closed)) :
      modeDims mode ip c E ⊆ modeDims mode ip c' E' := by
    rintro n ⟨u,s,hu,ho⟩
    exact ⟨u,s,fun i => ⟨(hu i).1,cut_weaken (hu i).2.1 he,(hu i).2.2⟩,ho⟩
  have hbb (c : Cut) (E : ℝ) := (hb E).mono (hsub c .closed E E (Or.inr ⟨le_rfl,rfl⟩))
  refine fun c => ⟨hbb c,transfer_count_law
    (N := fun k t => (sSup (modeDims mode ip k ((t/speed)^2)) : ℕ)) ?_ hl c⟩
  intro k k' s t hp hst
  exact Nat.cast_le.mpr (csSup_le_csSup' (hbb k' _)
    (hsub k k' _ _ (Or.inl (pow_lt_pow_left₀ (div_lt_div_of_pos_right hst hs)
      (div_pos hp hs).le (by decide)))))

/-- The top coclosed sector is empty and the degree zero constraint is vacuous. -/
def InteriorForms (Ω : Set (V d)) : Prop :=
  (∀ p, p ≤ d → ∀ w : Wall,
    PositiveLaw Ω (hodgeMode (p := p) Ω w false) (formPair Ω) 1
      (Nat.choose d p * a d) (w.sign * diffChoose (d-1) p * b d)) ∧
  ∀ p, 0 < p → p < d → ∀ w : Wall,
    PositiveLaw Ω (hodgeMode (p := p) Ω w true) (formPair Ω) 1
      (Nat.choose (d-1) p * a d) (w.sign * diffChoose (d-2) p * b d)

theorem forms_iff_interior (hΩ : Domain Ω) : FormsB Ω ↔ InteriorForms Ω := by
  refine ⟨fun h => ⟨fun p hp w => (h p hp w).1,
    fun p _ hp w => (h p hp.le w).2⟩,?_⟩
  rintro ⟨hf,hc⟩ p hp w
  refine ⟨hf p hp w,?_⟩
  rcases hp.eq_or_lt with rfl|hp
  · exact Hodge.coclosed_top hΩ w
  rcases Nat.eq_zero_or_pos p with rfl|h
  · have he : hodgeMode (p := 0) Ω w true = hodgeMode (p := 0) Ω w false := by
      funext s u
      simp [hodgeMode,coclosedAt]
    simpa only [he,Nat.choose_zero_right,diffChoose,ite_true] using hf 0 (Nat.zero_le _) w
  · exact hc p h hp w

end Weyl
