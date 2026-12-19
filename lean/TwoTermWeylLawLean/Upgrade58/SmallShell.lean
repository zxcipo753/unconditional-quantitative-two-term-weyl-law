module
public import TwoTermWeylLawLean.Upgrade58.BulkShell
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem collar_shell (hΩ : Domain Ω) (hs : Realization Ω D T S)
    (ht : BandTests Ω S) {s ε : ℝ} (hp : 0 < s) (he : 0 < ε) :
    ∃ k : Func d, ContDiff ℝ ∞ k ∧ (∀ y ∈ frontier Ω, k y = 1) ∧ (∀ y, ‖k y‖ ≤ 1) ∧
      ∀ᶠ r : ℝ in atTop, ∀ F, shell S r s F →
        ∑ i ∈ F, cutMass Ω k S i ≤ ε*r^(d-1) := by
  let M := a d * (2*d*s)
  obtain ⟨k,hk,h1,hb,hi⟩ := small_collar hΩ (show 0 < ε/(|M|+1) by positivity)
  have hw (x) : k x ^ 2 ∈ Icc (0:ℝ) 1 := by
    refine ⟨sq_nonneg _,?_⟩
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have hh := ht _ (hk.pow 2) hw s hp
  have ha : a d * (∫ x, k x ^ 2 ∂dx Ω) * (2*d*s) < ε := by
    rw [mul_right_comm,mul_comm]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show M ≤ |M|+1 by linarith [le_abs_self M]) (integral_nonneg fun x => sq_nonneg _))
        ((lt_div_iff₀ (by positivity)).mp hi)
  refine ⟨fun x => k x,Complex.ofRealCLM.contDiff.comp hk,fun y hy => by simp [h1 y hy],
    fun y => by simpa using hb y,?_⟩
  filter_upwards [hh.eventually (gt_mem_nhds ha),eventually_ge_atTop s] with r h hr
  intro F hf
  have hr' := hp.trans_le hr
  have h' := ((div_lt_iff₀ (by positivity : 0 < r^(d-1))).mp h).le
  rw [bulk_sum hs k hk.continuous hb,bulk_sum hs k hk.continuous hb] at h'
  exact (shell_sum hs hr hp hf _ (cut_nonneg _)).trans h'

def SmallShell (hs : Realization Ω D T S) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ F, shell S r s F →
    bandMass hs F ≤ ε*r^d

set_option maxHeartbeats 800000 in
theorem small_of_tests (hΩ : Domain Ω) (hs : Realization Ω D (constantOp Ω 0) S)
    (hc : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (ht : BandTests Ω S) : SmallShell hs := by
  intro s hp ε he
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  obtain ⟨A,hA,ha⟩ := shell_card hs hc hd hp
  obtain ⟨C,hC,hm⟩ := mode_local_trace hΩ hs
  let L := 22*C*A/ε + 1
  have hl : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have hl' := zero_lt_one.trans_le hl
  let δ := ε/(2*C*L)
  obtain ⟨k,hk,h1,hb,h⟩ := collar_shell hΩ hs ht hp (show 0 < δ by unfold δ; positivity)
  obtain ⟨B,hB,hm'⟩ := hm k hk h1 hb
  filter_upwards [ha,h,eventually_ge_atTop 1,eventually_ge_atTop B,eventually_ge_atTop s]
    with r hr hk' hr₁ hr₂ hr₃
  intro F hf
  have hr' := zero_lt_one.trans_le hr₁
  have ht' : 1 ≤ r*L := one_le_mul_of_one_le_of_one_le hr₁ hl
  have bound (i) (hi : i ∈ F) :
      ‖wallVector hs i‖^2 ≤ C * (11*r/L + r*L*cutMass Ω k S i) := by
    refine (hm' i _ ht').trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hC.le)
    rw [div_le_div_iff₀ (by positivity) hl']
    have hu := (hf i hi).2.trans (pow_le_pow_left₀ (by positivity)
      (show r+s ≤ 2*r by linarith) _)
    have htop : 2*(S.μ i+1)+B ≤ 11*r^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right htop hl'.le).trans_eq (by ring)
  refine (Finset.sum_le_sum bound).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (hr F hf) (by positivity : 0 ≤ 11*r/L))
    (mul_le_mul_of_nonneg_left (hk' F hf) (by positivity : 0 ≤ r*L))) hC.le).trans ?_
  have hL : 11*C*A/L ≤ ε/2 := by
    rw [div_le_iff₀ hl']
    unfold L
    field_simp
    linarith
  have hδ : C*L*δ = ε/2 := by unfold δ; field_simp
  calc
    _ = (11*C*A/L + C*L*δ)*r^d := by
      rw [show r^d = r^(d-1)*r by rw [← pow_succ,Nat.sub_add_cancel hd]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Weyl.Upgrade58.NonlocalRobinTraceNorm

