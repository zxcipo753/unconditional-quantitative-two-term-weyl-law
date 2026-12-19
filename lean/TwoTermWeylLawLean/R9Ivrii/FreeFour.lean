module
public import TwoTermWeylLawLean.R9Ivrii.FreeBridge

/-! # Four contacts with an intervening free mirror -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc RegularWord
variable {n : ℕ} {P : Path n} {g : Motion n} {e a : Axes n} {b c : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

theorem HighMirror.nonquadric {G : Graph n} (h : HighMirror G) : NonquadricMirror G := by
  obtain ⟨F,hz,hi,hd⟩ := h
  exact ⟨F,hz,hi,by omega⟩

theorem free_four_exclude (h : Valid 4 P) (hs : Start P e b)
    (hA : HighMirror (P.graph 0)) (hB : HighMirror (P.graph 1))
    (hC : (P.graph 2).nonalgebraic) (hD : HighMirror (P.graph 3)) :
    scale ι (P.u 0) e ∉ cut (PhaseFrac n) b P 4 := by
  have h2 := h.prefix (by decide : 2 ≤ 4)
  have h3 := h.suffix (by decide : 1+3 ≤ 4)
  have h23 := h3.suffix (by decide : 1+2 ≤ 3)
  have h₁ := h3.prefix (by decide : 1 ≤ 3)
  have h₂ := h23.prefix (by decide : 1 ≤ 2)
  have h₃ := h23.suffix (by decide : 1+1 ≤ 2)
  obtain ⟨a,c,ha,hc,hj⟩ := h3.full
  obtain ⟨f,d,hf,hd,hk⟩ := h23.full
  obtain ⟨k,t,ht,hl,hj'⟩ := h₃.full
  have hs1 : Start (P.suffix 1) a c := ⟨ha,hc,hj⟩
  have hs2 : Start ((P.suffix 1).suffix 1) f d := ⟨hf,hd,hk⟩
  have hs3 : Start (((P.suffix 1).suffix 1).suffix 1) k t := ⟨ht,hl,hj'⟩
  obtain ⟨hab,_⟩ := high_link h2 hs hs1 hA hB
  obtain ⟨T,r,ε,_,sD,ho⟩ := h₃.nonquadric_sheet hs3 hD.nonquadric
  obtain ⟨N,m,δ,hm,sB,_⟩ := h₁.back.nonquadric_sheet
    (show Start ((P.suffix 1).back 1) f d from ⟨hf,hd,hk⟩) hB.nonquadric
  rw [← pathField_reverse_C n h₁ ha hc hf hd] at sB
  have hr := regular_path h₂ hs2 (fun i hi => by
    obtain rfl : i = 0 := by omega
    exact hC)
  have hr' := regular_path h₂.back
    (show Start (((P.suffix 1).suffix 1).back 1) k t from ⟨ht,hl,hj'⟩) (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact hC)
  rw [← pathField_reverse_C n h₂ hf hd ht hl] at hr'
  have hz := (scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
    hs3.first (fun i => (hs3.chart i).1)).square (h₃.unit 0 (Nat.zero_le _))
  intro hx
  apply free_bridge hab sB hm sD hr hr' hz ho
  change scale φ (P.u 3) k ∈ singleField P b ⊔ (singleField (P.suffix 1) c ⊔
    (singleField ((P.suffix 1).suffix 1) d ⊔ singleField (((P.suffix 1).suffix 1).suffix 1) t))
  rw [← four_fields h hs hs1 hs2 hs3,pathField_complex_eq]
  have hy := imaginaryBase_mem (fracToAlg n) (phaseI n)
    (scale_at_earlier_cut (PhaseFrac n) hs h (by decide : 3 ≤ 4) hx k)
  rw [scale,map_inv₀] at hy
  exact hy

theorem four_grows (hn : 1 ≤ n) (h : Valid 4 P) (hs : Start P e c)
    (hp : ∀ i < 2, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (hnp : ¬ IsHyperplaneStep P 2)
    (hm : scale ι (P.u 0) e ∈ cut (PhaseFrac n) c P 4) :
    cut (PhaseFrac n) c P 2 ≠ cut (PhaseFrac n) c P 1 := by
  intro he
  obtain ⟨a,b,hb,hl,hj⟩ := h.full_at 1 (by decide)
  have ht : Start (P.suffix 1) a b := ⟨hb,hl,hj⟩
  have heq := (h.prefix (by decide : 2 ≤ 4)).equal_pair hs ht
    (fun i h2 ha => hp i h2 (.inl ((h.nonalgebraic_at (by omega : i < 4)).mp ha)))
    (fun i h2 ha => hp i h2 (.inr ha)) he
  have hy := scale_at_earlier_cut (PhaseFrac n) hs h (by decide : 1 ≤ 4) hm a
  have hx := imaginaryBase_mem (fracToAlg n) (phaseI n) hy
  rw [scale, map_inv₀] at hx
  change scale φ (P.u 1) a ∈ complexifySubfield n (pathField ℝ ι c 4 P).toSubfield at hx
  rw [← pathField_complex_eq, pathField_split_C n h (by decide : 1 ≤ 4)
    hs.first hs.chart ht.first ht.chart, heq,
    sup_eq_right.mpr (show (pathField ℂ φ b 1 (P.suffix 1)).toSubfield ≤
      (pathField ℂ φ b 3 (P.suffix 1)).toSubfield from path_mono _ _ _ (by decide : 1 ≤ 3)),pathField_complex_eq] at hx
  apply three_nonplanar hn (h.suffix (by decide : 1+3 ≤ 4)) ht hnp
  apply imaginary_descent (fracToAlg n) (phaseI_sq n) (phase_real n)
  rw [scale,map_inv₀]
  exact hx

theorem free_four_forces (hn : 1 ≤ n) (h : Valid 4 P) (hs : Start P e b)
    (hp : ∀ i < 2, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (hnp : ¬ IsHyperplaneStep P 2) (hf : AlgebraicIndependent ℝ (P.p 3))
    (hm : scale ι (P.u 0) e ∈ cut (PhaseFrac n) b P 4) : ¬ LightMark (P.p 4) := by
  have h3 := h.prefix (by decide : 3 ≤ 4)
  have H := hs.algebraic_pair hn (h.prefix (by decide)) hp (four_grows hn h hs hp hnp hm)
  have ht : FreeCut (PhaseFrac n) b P 2 := hs.first_free h3
    (fun i hi he => hp i hi (.inl he)) hf
  exact fun hl => (H.step hn h3 hs (.inl ht)).last.exclude_light hn h hs hl hm

end Ivrii.Formal
