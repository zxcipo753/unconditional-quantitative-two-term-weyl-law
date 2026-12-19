module
public import TwoTermWeylLawLean.R9Copies

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal
namespace Weyl.Phase
open Windows Packets HalfSpace Upgrade58.NonlocalRobinTraceNorm
variable {d p m : ℕ} {Ω : Set (V d)} {N M : ℝ → ℝ} {A B : ℝ} {R : Wall → ℝ → ℝ}

def formCopies (R : Wall → ℝ → ℝ) (w : Wall) (n p : ℕ) (t : ℝ) :=
  (n.choose p : ℝ) * R w t +
    (if p = 0 then 0 else (n.choose (p-1) : ℝ)) * R (opposite w) t

theorem form_copy_law (hR : reference Ω R) (w : Wall) (n p : ℕ) :
    Law Ω (formCopies R w n p) ((Nat.choose (n+1) p : ℝ)*a d)
      (w.sign*diffChoose n p*b d) := by
  convert (multiple (hR w) (n.choose p)).add (multiple (hR (opposite w))
    (if p = 0 then 0 else (n.choose (p-1) : ℝ))) using 1
  · rfl
  · cases p with
    | zero => simp
    | succ k => simp only [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_ne_zero,ite_false,
        Nat.add_sub_cancel]; ring
  · rw [opposite_sign,diffChoose]
    ring

def FormCopies (Ω : Set (V d)) (R : Wall → ℝ → ℝ) :=
  (∀ p, p ≤ d → ∀ w, matchAt d (formCount (p:=p) Ω w false) (formCopies R w (d-1) p)) ∧
  ∀ p, 0 < p → p < d → ∀ w,
    matchAt d (formCount (p:=p) Ω w true) (formCopies R w (d-2) p)

theorem form_copies (hΩ : Domain Ω) (hR : reference Ω R) :
    FormCopies Ω R ↔ FormMeans Ω := by
  have hd := hΩ.1
  rw [form_means hΩ]
  apply and_congr
  · refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun w => ?_
    have h := form_copy_law hR w (d-1) p
    rw [show d-1+1=d by omega] at h
    rw [positive_count hΩ (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hp)) (coefficient_pos _))]
    exact match_iff h
  refine forall_congr' fun p => forall_congr' fun _ => forall_congr' fun hp =>
    forall_congr' fun w => ?_
  have h := form_copy_law hR w (d-2) p
  rw [show d-2+1=d-1 by omega] at h
  rw [positive_count hΩ (mul_pos (Nat.cast_pos.mpr
    (Nat.choose_pos (show p ≤ d-1 by omega))) (coefficient_pos _))]
  exact match_iff h

end Weyl.Phase
