module
public import TwoTermWeylLawLean.R9Ivrii.PlaneProjection
public import TwoTermWeylLawLean.R9Ivrii.FractionalLinear

/-! ## A planar square forces a common bilinear equation in null coordinates -/

public section
noncomputable section
namespace Ivrii.Formal

variable {L M : Type} [Field L] [CharZero L] [Field M] [CharZero M]

theorem coupled_bilinear {F : Subfield M} {x y v w : M}
    (hx : Transcendental F x) (hy : Transcendental F y)
    (hv : Transcendental F v) (hw : Transcendental F w)
    (h : Coupled F x y v w) (h' : Coupled F v w x y) :
    ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, ∃ d ∈ F,
      c*x+d ≠ 0 ∧ v*(c*x+d) = a*x+b ∧ w*(c*y+d) = a*y+b := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hn,he⟩ :=
    fractional_linear hx (h.rational hx hy) (h'.rational hv hw)
  refine ⟨a,ha,b,hb,c,hc,d,hd,hn,he,?_⟩
  obtain ⟨N,_,_,f,g,hfg,hxy⟩ := align_values hx hy
  have hvw := h f g hfg hxy
  apply g.injective
  have he' := congrArg f he
  simp only [map_mul,map_add,hfg a ha,hfg b hb,hfg c hc,hfg d hd,hxy,hvw] at he'
  simpa only [map_mul,map_add] using he'

variable [Algebra L M] [Algebra.IsSeparable L M]
    {G H : Graph 1} {p r : V 1} {ι : R 1 →+* L} {E : Subfield L}
    {a b : Axis 1} {z : M}

theorem RealChord.bilinear (h : RealChord ι E G H p r)
    (hs : ChordSquare ι E G H p r) (hab : a ≠ b) (hz : z ^ 2 = -1) :
    let j := algebraMap L M
    let F := imaginaryBase E j z
    let X := fun k => j (ι (r k))
    let Y := fun k => j (ι (p k))
    let u := light z a b X
    let v := light (-z) a b X
    let u' := light z a b Y
    let v' := light (-z) a b Y
    ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, ∃ D ∈ F,
      C*u+D ≠ 0 ∧ v*(C*u+D) = A*u+B ∧ v'*(C*u'+D) = A*u'+B := by
  have hn : (-z) ^ 2 = -1 := by rw [neg_sq,hz]
  have h1 := h.transcendental_light hab hz
  obtain ⟨h2a,h2b⟩ := h.transcendental_light hab hn
  rw [imaginaryBase_neg] at h2a h2b
  refine coupled_bilinear h1.1 h1.2 h2a h2b (h.coupled hs (algebraMap L M) hab hz) ?_
  intro N _ _ f g he hx
  have he' : ∀ t ∈ imaginaryBase E (algebraMap L M) (-z), f t = g t := by
    rwa [imaginaryBase_neg]
  simpa only [neg_neg] using h.coupled hs (algebraMap L M) hab hn f g he' hx

end Ivrii.Formal
