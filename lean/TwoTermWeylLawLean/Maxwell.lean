module

public import TwoTermWeylLawLean.Coefficients

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

namespace Electric
variable {Ω : Set (V 3)} {s : ℝ}

def decode (u : Form 3 1) : Electrical := fun i => component u (fun _ => axis i)

def encode (E : Electrical) : Form 3 1 := fun x =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (V 3) ℂ (0 : Fin 1)
    (∑ i : Fin 3, (EuclideanSpace.proj i).smulRight (E i x))

theorem eval_encode (E : Electrical) (x : V 3) (w : Fin 1 → V 3) :
    encode E x w = ∑ i, (w 0 i) • E i x := by
  change (∑ i : Fin 3, (EuclideanSpace.proj i).smulRight (E i x)) (w 0) = _
  rw [sum_apply]
  rfl

theorem decode_encode (E : Electrical) : decode (encode E) = E := by
  funext i x
  change encode E x (fun _ => axis i) = E i x
  rw [eval_encode]
  simp [axis,PiLp.single_apply]

def ip (Ω : Set (V 3)) (u v : Electrical) : ℂ := ∑ i, pair Ω (u i) (v i)

theorem ip_decode (u v : Form 3 1) : ip Ω (decode u) (decode v) = formPair Ω u v := by
  unfold ip formPair
  rw [Nat.factorial_one,Nat.cast_one,div_one]
  symm
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3))
  intro I
  have he : axis ∘ I = (fun _ => axis (I default)) := by
    funext i
    simp only [Function.comp_apply,Subsingleton.elim i (default : Fin 1)]
  rw [he]
  rfl

theorem ip_encode (u v : Electrical) : formPair Ω (encode u) (encode v) = ip Ω u v := by
  rw [← ip_decode, decode_encode, decode_encode]

theorem codiff_decode (u : Form 3 1) (x : V 3) (w : Fin 0 → V 3) :
    codiff u x w = -∑ i, fderiv ℝ (decode u i) x (axis i) := by
  unfold codiff decode
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : Fin.cons (α := fun _ => V 3) (axis i) w = (fun _ => axis i) := by
    funext j
    fin_cases j
    rfl
  rw [he]

theorem normal_multiple (T : V 3 →L[ℝ] ℂ) (N : V 3)
    (h : ∀ v, ⟪v,N⟫ = 0 → T v = 0) :
    ∃ z : ℂ, ∀ i, T (axis i) = z * (N i : ℂ) := by
  by_cases hn : N = 0
  · refine ⟨0,fun i => ?_⟩
    rw [zero_mul]
    exact h _ (by simp [hn])
  have hpos : 0 < ⟪N,N⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hn) 2
  refine ⟨T N / (⟪N,N⟫ : ℂ),fun i => ?_⟩
  have he := h (axis i - (N i / ⟪N,N⟫) • N) (by
    rw [inner_sub_left,real_inner_smul_left,div_mul_cancel₀ _ hpos.ne']
    simp [axis,EuclideanSpace.inner_single_left])
  rw [map_sub,map_smul,sub_eq_zero,Complex.real_smul,Complex.ofReal_div] at he
  rw [he]
  ring

theorem decode_mode (s : ℝ) (u : Form 3 1)
    (h : hodgeMode Ω .dirichlet true s u) : electricMode Ω s (decode u) := by
  refine ⟨fun i => h.1 _,?_,?_⟩
  · intro x hx
    have hh := (h.2.1 x hx).2 rfl
    rw [coclosedAt] at hh
    have hz := hh Fin.elim0
    rw [codiff_decode,neg_eq_zero] at hz
    exact ⟨hz,fun i => (h.2.1 x hx).1 _⟩
  · intro y hy
    let T := (ContinuousAlternatingMap.ofSubsingleton ℝ (V 3) ℂ (0 : Fin 1)).symm (u y)
    apply normal_multiple T (normal Ω y)
    intro v hv
    exact (h.2.2 y hy).2 (fun _ => v) (fun _ => hv)

theorem lap_linear (E : Electrical) (h : ∀ i, ContDiff ℝ ∞ (E i))
    (a : Fin 3 → ℝ) (x : V 3) :
    lap (∑ i, a i • E i) x = ∑ i, a i • lap (E i) x := by
  have hc : ∀ i, ContDiffAt ℝ ((2 : ℕ) : ℕ∞ω) (E i) x :=
    fun i => ((h i).of_le (by simp)).contDiffAt
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      ContDiffAt ℝ ((2 : ℕ) : ℕ∞ω) (a i • E i) x :=
    fun i _ => (hc i).const_smul (a i)
  unfold lap coordJet
  rw [iteratedFDeriv_sum_apply hs]
  simp only [sum_apply, iteratedFDeriv_const_smul_apply (hc _),
    smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem encode_mode (s : ℝ) (E : Electrical) (h : electricMode Ω s E) :
    hodgeMode Ω .dirichlet true s (encode E) := by
  have he : ∀ w : Fin 1 → V 3, component (encode E) w = ∑ i, w 0 i • E i := by
    intro w
    funext x
    simp only [component, eval_encode, Finset.sum_apply, Pi.smul_apply]
  refine ⟨?_,?_,?_⟩
  · intro v
    rw [he]
    have hs : ContDiff ℝ ∞ (fun x => ∑ i, v 0 i • E i x) :=
      ContDiff.sum (f := fun i x => v 0 i • E i x) (fun i _ => (h.1 i).const_smul (v 0 i))
    convert hs using 1
    ext x
    simp only [Finset.sum_apply,Pi.smul_apply]
  · intro x hx
    have hz : coclosedAt 1 (encode E) x := by
      rw [coclosedAt]
      intro w
      rw [codiff_decode,decode_encode,(h.2.1 x hx).1,neg_zero]
    refine ⟨?_,fun _ => hz⟩
    intro v
    rw [he,lap_linear E h.1,eval_encode,Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_neg, (h.2.1 x hx).2 i,mul_smul_comm]
  · intro y hy
    have hz : (∑ i, fderiv ℝ (E i) y (axis i)) = 0 := by
      have hc : Continuous (fun x => ∑ i, fderiv ℝ (E i) x (axis i)) := by
        apply continuous_finsetSum
        intro i _
        exact ((h.1 i).continuous_fderiv (by simp)).clm_apply continuous_const
      exact (isClosed_eq hc continuous_const).closure_subset_iff.mpr
        (show Ω ⊆ {x | (∑ i, fderiv ℝ (E i) x (axis i)) = 0} from
          fun x hx => (h.2.1 x hx).1) hy.1
    constructor
    · rw [lowerTrace]
      intro w _
      rw [codiff_decode,decode_encode,hz,neg_zero]
    · intro v hv
      obtain ⟨z,hz'⟩ := h.2.2 y hy
      have hh := hv 0
      rw [PiLp.inner_apply] at hh
      have hh' : (∑ i, normal Ω y i * v 0 i) = 0 := by simpa [Real.inner_apply] using hh
      rw [eval_encode]
      calc
        _ = z * ((∑ i, normal Ω y i * v 0 i : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hz',Complex.real_smul,Complex.ofReal_mul]
          ring
        _ = _ := by rw [hh',Complex.ofReal_zero,mul_zero]

theorem mode_dimensions (Ω : Set (V 3)) (c : Cut) (E : ℝ) :
    modeDims (electricMode Ω) (ip Ω) c E =
      modeDims (hodgeMode (p := 1) Ω .dirichlet true) (formPair Ω) c E :=
  Set.Subset.antisymm (modeDims_map encode encode_mode ip_encode _ _)
    (modeDims_map decode decode_mode ip_decode _ _)

end Electric

/-- The multiplicity comparison uses only the two realizations, so
neither the coefficient nor the asymptotic error enters as an assumption. -/
theorem maxwell_from_forms (h : ∀ Ω : Set (V 3), Domain Ω → FormsB Ω) : MaxwellB := by
  intro Ω hΩ c hc k
  obtain ⟨hb,hl⟩ := (h Ω hΩ 1 (by decide) .dirichlet).2 k
  constructor
  · intro E
    rw [show (fun u v : Electrical => ∑ i, pair Ω (u i) (v i)) = Electric.ip Ω by rfl,
      Electric.mode_dimensions]
    exact hb E
  · have hr := hl.rescale hc
    rw [(maxwell_coefficients c hc).1,(maxwell_coefficients c hc).2,zero_div] at hr
    simp only [div_one, ← Electric.mode_dimensions] at hr
    exact hr

end Weyl

