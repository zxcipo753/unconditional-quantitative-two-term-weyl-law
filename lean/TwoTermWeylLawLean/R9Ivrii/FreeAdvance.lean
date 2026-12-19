module
public import TwoTermWeylLawLean.R9Ivrii.TrackedStep

/-! ## A free mark preserves the null arc and its orientation obstruction

The height and a transcendence basis for the individual jets become
fresh constants. The remaining jet values lift uniquely on their
prescribed sheets over the varying position. -/

@[expose] public section
noncomputable section
open Set
namespace Ivrii.Formal.NullArc

variable {n q : ℕ} {P : Path n} {e a : Axes n} {c : Vars n → R n}
    {L : Type} [Field L] [Algebra ℝ L] [Algebra (R n) L] {x : L}

local notation "ι" => algebraMap (R n) L

def AtCut (c : Vars n → R n) (P : Path n) (q : ℕ) (a : Axes n) (x : L) : Prop :=
  ∃ (K T : Type) (_ : Field K) (_ : Field T) (_ : Algebra ℝ K) (_ : IsAlgClosed K)
    (_ : Algebra (PowerSeries K) T) (_ : IsFractionRing (PowerSeries K) T)
    (f : cut L c P q →+* T), OverReals K f ∧ Unoriented f x ∧
    RayImage K f a (ι ∘ P.p q) (ι ∘ P.u q)

theorem AtCut.exclude (h : AtCut c P q a x) : x ∉ cut L c P q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hx,_⟩ := h
  exact hx.exclude

theorem generated_in_hull {I : Type} (t : Set L) (p : I → L) :
    generated (coords p) t ≤ hull (Sum.elim (Subtype.val : t → L) p) := by
  let w := Sum.elim (Subtype.val : t → L) p
  exact generated_le (coords_le (real_hull w) (fun i => in_hull w (.inr i)))
    (fun x hx => in_hull w (.inl ⟨x,hx⟩))

variable [CharZero L] [IsFractionRing (R n) L] [IsScalarTower ℝ (R n) L]

theorem extend_free_cut (hn : 1 ≤ n) (h : Valid (q+1) P)
    (h0 : Start P e c) (hc : FreeCut L c P q)
    {K T : Type} [Field K] [Field T] [Algebra ℝ K]
    [Algebra (PowerSeries K) T] [IsFractionRing (PowerSeries K) T]
    {f : cut L c P q →+* T} (hf : OverReals K f)
    (ha : RayImage K f a (ι ∘ P.p q) (ι ∘ P.u q)) :
    ∃ (B : Type) (_ : Field B) (_ : Algebra ℝ B) (_ : IsAlgClosed B)
      (j : K →ₐ[ℝ] B) (k : T →+* FractionRing (PowerSeries B))
      (g : cut L c P (q+1) →+* FractionRing (PowerSeries B)), ArcChange j k ∧
      Extends (k.comp f) g ∧ RayImage B g a (ι ∘ P.p (q+1)) (ι ∘ P.u (q+1)) := by
  have hk : P.u q (a none) ≠ 0 := fun he => ha.1 (by rw [Function.comp_apply,he,map_zero])
  have hl : ι ∘ P.p (q+1) = ι ∘ P.p q + ι (P.travel q) • (ι ∘ P.u q) := by
    rw [h.line q (Nat.lt_succ_self q)]
    funext i
    simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
  have ha' : RayImage K f a (ι ∘ P.p (q+1)) (ι ∘ P.u q) :=
    hl.symm ▸ ha.shift (ι (P.travel q))
  let p := ι ∘ P.p (q+1)
  obtain ⟨t,hi,hjet⟩ := h0.free_parameters L h hc hk
  let w : t → L := Subtype.val
  let v := Sum.elim w (fun _ : Unit => p (a none))
  obtain ⟨B,hB,hBR,hBA,j,k,z,hk',hz,g,hg,hg'⟩ := assign_parameters (v := v) hi K f
  have hf' := hk'.real hf
  obtain ⟨M,hM,hMS,hMR,htr,o,ψ,δ,hδ⟩ := (hf'.extend hg).display
  have he (i) : ψ (v i) = constantMap M (z i) := by
    have ht := hδ.eq (v i) (generated_mem (cut L c P q) (mem_range_self i))
    rw [hg'] at ht
    exact ht.trans (hδ.series _)
  have hδ' := hδ.restrict hg
  obtain ⟨r,τ,A,d,hτ,hi',ha'',hd,hu⟩ := ha'.track (w := w) (ψ := ψ) hn o hk' hz hδ'
    (fun i => he (.inl i)) (he (.inr ()))
  have hj (is) : ι ((P.graph q).jet (P.p (q+1)) is) ∈ hull (Sum.elim w p) :=
    hull_closed (algebraic_mono (generated_in_hull t p) (hjet is))
  obtain ⟨g',he',hh⟩ := hτ.advance (a := a) (A := A) h0 h hδ' hj hi' ha'' hd hu
  exact ⟨B,hB,hBR,hBA,j,k,g',hk',he',hh⟩

theorem AtCut.free_step (H : AtCut c P q a x) (hn : 1 ≤ n) (h : Valid (q+1) P)
    (h0 : Start P e c) (hc : FreeCut L c P q) : AtCut c P (q+1) a x := by
  obtain ⟨K,T,hK,hT,hr,hal,hS,hT',f,hf,hx,ha⟩ := H
  obtain ⟨B,hB,hBR,hBA,j,k,g,hk',he',hh⟩ := extend_free_cut hn h h0 hc hf ha
  exact ⟨B,FractionRing (PowerSeries B),hB,inferInstance,hBR,hBA,inferInstance,inferInstance,g,
    (hk'.real hf).extend he',(hk'.unoriented hx).extend he',hh⟩

end Ivrii.Formal.NullArc
