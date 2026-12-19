module

public import TwoTermWeylLawLean.SemialgGrowth
public import TwoTermWeylLawLean.JetAlgebra

@[expose] public section
noncomputable section

open Set

namespace Weyl
namespace RealQE

/-! ## Named-index polynomial functions and semialgebraic sets -/

def IsPolyFun {ι : Type} (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial ι ℝ, ∀ x : ι → ℝ, f x = MvPolynomial.eval x P

theorem isPolyFun_const {ι : Type} (c : ℝ) : IsPolyFun (fun _ : ι → ℝ => c) :=
  ⟨MvPolynomial.C c,fun _ => by simp⟩

theorem isPolyFun_proj {ι : Type} (i : ι) : IsPolyFun (fun x : ι → ℝ => x i) :=
  ⟨MvPolynomial.X i,fun _ => by simp⟩

theorem isPolyFun_add {ι : Type} {f g : (ι → ℝ) → ℝ} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun (fun x => f x + g x) := by
  obtain ⟨P,hP⟩ := hf; obtain ⟨Q,hQ⟩ := hg
  exact ⟨P + Q,fun x => by simp [hP x,hQ x]⟩

theorem isPolyFun_sub {ι : Type} {f g : (ι → ℝ) → ℝ} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun (fun x => f x - g x) := by
  obtain ⟨P,hP⟩ := hf; obtain ⟨Q,hQ⟩ := hg
  exact ⟨P - Q,fun x => by simp [hP x,hQ x]⟩

theorem isPolyFun_neg {ι : Type} {f : (ι → ℝ) → ℝ} (hf : IsPolyFun f) :
    IsPolyFun (fun x => -f x) := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨-P,fun x => by simp [hP x]⟩

theorem isPolyFun_mul {ι : Type} {f g : (ι → ℝ) → ℝ} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun (fun x => f x * g x) := by
  obtain ⟨P,hP⟩ := hf; obtain ⟨Q,hQ⟩ := hg
  exact ⟨P * Q,fun x => by simp [hP x,hQ x]⟩

theorem isPolyFun_pow {ι : Type} {f : (ι → ℝ) → ℝ} (hf : IsPolyFun f) (e : ℕ) :
    IsPolyFun (fun x => (f x) ^ e) := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨P ^ e,fun x => by simp [hP x]⟩

theorem isPolyFun_sum {ι α : Type} (s : Finset α) (f : α → (ι → ℝ) → ℝ)
    (hf : ∀ a ∈ s, IsPolyFun (f a)) : IsPolyFun (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyFun_const (0 : ℝ)
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact isPolyFun_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem isPolyFun_prod {ι α : Type} (s : Finset α) (f : α → (ι → ℝ) → ℝ)
    (hf : ∀ a ∈ s, IsPolyFun (f a)) : IsPolyFun (fun x => ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyFun_const (1 : ℝ)
  | @insert a s ha ih =>
    have hfun : (fun x => ∏ b ∈ insert a s, f b x) = fun x => f a x * ∏ b ∈ s, f b x :=
      funext fun x => Finset.prod_insert ha
    rw [hfun]
    exact isPolyFun_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem isPolyFun_continuous {ι : Type} {f : (ι → ℝ) → ℝ} (hf : IsPolyFun f) :
    Continuous f := by
  obtain ⟨P,hP⟩ := hf
  have heq : f = fun x => MvPolynomial.eval x P := funext hP
  rw [heq]
  have haux : ∀ Q : MvPolynomial ι ℝ, Continuous (fun x : ι → ℝ => MvPolynomial.eval x Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [continuous_const]
    | add p q ihp ihq => simp only [map_add]; exact ihp.add ihq
    | mul_X p i ihp => simp only [map_mul,MvPolynomial.eval_X]; exact ihp.mul (continuous_apply i)
  exact haux P

/-! ## Jet operations preserve `IsPolyFun` -/

theorem isPolyFun_constJet {ι : Type} {m k : ℕ} {c : (ι → ℝ) → ℝ} (hc : IsPolyFun c)
    (α : Jet.Mon m k) : IsPolyFun (fun x => Jet.constJet (c x) α) := by
  unfold Jet.constJet
  split_ifs
  · exact hc
  · exact isPolyFun_const 0

theorem isPolyFun_addJet {ι : Type} {m k : ℕ} {a b : (ι → ℝ) → Jet.Mon m k → ℝ}
    (ha : ∀ α, IsPolyFun (fun x => a x α)) (hb : ∀ α, IsPolyFun (fun x => b x α))
    (α : Jet.Mon m k) : IsPolyFun (fun x => Jet.addJet (a x) (b x) α) :=
  isPolyFun_add (ha α) (hb α)

theorem isPolyFun_subJet {ι : Type} {m k : ℕ} {a b : (ι → ℝ) → Jet.Mon m k → ℝ}
    (ha : ∀ α, IsPolyFun (fun x => a x α)) (hb : ∀ α, IsPolyFun (fun x => b x α))
    (α : Jet.Mon m k) : IsPolyFun (fun x => Jet.subJet (a x) (b x) α) :=
  isPolyFun_sub (ha α) (hb α)

theorem isPolyFun_smulJet {ι : Type} {m k : ℕ} {c : (ι → ℝ) → ℝ} {a : (ι → ℝ) → Jet.Mon m k → ℝ}
    (hc : IsPolyFun c) (ha : ∀ α, IsPolyFun (fun x => a x α))
    (α : Jet.Mon m k) : IsPolyFun (fun x => Jet.smulJet (c x) (a x) α) :=
  isPolyFun_mul hc (ha α)

theorem isPolyFun_mulJet {ι : Type} {m k : ℕ} {a b : (ι → ℝ) → Jet.Mon m k → ℝ}
    (ha : ∀ α, IsPolyFun (fun x => a x α)) (hb : ∀ α, IsPolyFun (fun x => b x α))
    (γ : Jet.Mon m k) : IsPolyFun (fun x => Jet.mulJet (a x) (b x) γ) := by
  unfold Jet.mulJet
  apply isPolyFun_sum; intro α _
  apply isPolyFun_sum; intro β _
  split_ifs
  · exact isPolyFun_mul (ha α) (hb β)
  · exact isPolyFun_const 0

theorem isPolyFun_powJet {ι : Type} {m k : ℕ} {a : (ι → ℝ) → Jet.Mon m k → ℝ}
    (ha : ∀ α, IsPolyFun (fun x => a x α)) :
    ∀ (e : ℕ) (γ : Jet.Mon m k), IsPolyFun (fun x => Jet.powJet (a x) e γ)
  | 0, γ => isPolyFun_constJet (isPolyFun_const 1) γ
  | e + 1, γ => isPolyFun_mulJet (isPolyFun_powJet ha e) ha γ

theorem isPolyFun_prodJet {ι : Type} {m d k : ℕ} {f : (ι → ℝ) → Fin d → Jet.Mon m k → ℝ}
    (hf : ∀ j α, IsPolyFun (fun x => f x j α)) (β : Fin d → ℕ) (γ : Jet.Mon m k) :
    IsPolyFun (fun x => Jet.prodJet (f x) β γ) := by
  have haux : ∀ (r : ℕ) (hr : r ≤ d) (γ : Jet.Mon m k),
      IsPolyFun (fun x => Jet.prodJetAux (f x) β r hr γ) := by
    intro r
    induction r with
    | zero => intro hr γ; exact isPolyFun_constJet (isPolyFun_const 1) γ
    | succ r ih =>
      intro hr γ
      exact isPolyFun_mulJet (ih (Nat.le_of_succ_le hr))
        (isPolyFun_powJet (hf ⟨r,hr⟩) (β ⟨r,hr⟩)) γ
  exact haux d le_rfl γ

theorem isPolyFun_compJet {ι : Type} {m d k kd : ℕ}
    {c : (ι → ℝ) → Jet.Mon d kd → ℝ} {f : (ι → ℝ) → Fin d → Jet.Mon m k → ℝ}
    (hc : ∀ β, IsPolyFun (fun x => c x β)) (hf : ∀ j α, IsPolyFun (fun x => f x j α))
    (α : Jet.Mon m k) : IsPolyFun (fun x => Jet.compJet (c x) (f x) α) := by
  unfold Jet.compJet
  apply isPolyFun_sum; intro β _
  exact isPolyFun_mul (hc β) (isPolyFun_prodJet hf (fun j => (β.1 j).val) α)

theorem isPolyFun_derivJet {ι : Type} {d k : ℕ} (j : Fin d)
    {c : (ι → ℝ) → Jet.Mon d k → ℝ} (hc : ∀ β, IsPolyFun (fun x => c x β))
    (β : Jet.Mon d k) : IsPolyFun (fun x => Jet.derivJet j (c x) β) := by
  unfold Jet.derivJet
  split_ifs with h
  · exact isPolyFun_mul (isPolyFun_const _) (hc _)
  · exact isPolyFun_const 0

/-! ## Semialgebraic sets over arbitrary finite index types -/

def IsSemialgOn {ι : Type} [Fintype ι] (S : Set (ι → ℝ)) : Prop :=
  IsSemialg {x : Fin (Fintype.card ι) → ℝ | x ∘ Fintype.equivFin ι ∈ S}

theorem isSemialgOn_congr {ι : Type} [Fintype ι] {S T : Set (ι → ℝ)}
    (h : ∀ x, x ∈ S ↔ x ∈ T) (hS : IsSemialgOn S) : IsSemialgOn T := by
  have heq : S = T := Set.ext h
  rwa [← heq]

theorem isSemialgOn_eq {ι : Type} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : IsPolyFun f) (hg : IsPolyFun g) : IsSemialgOn {x | f x = g x} := by
  obtain ⟨P,hP⟩ := isPolyFun_sub hf hg
  let e := Fintype.equivFin ι
  refine isSemialg_congr (fun x => ?_) (isSemialg_eq (MvPolynomial.rename e P))
  simp only [mem_ofPred_eq,MvPolynomial.eval_rename]
  have h1 := hP (x ∘ e)
  change (f (x ∘ e) - g (x ∘ e)) = MvPolynomial.eval (x ∘ e) P at h1
  rw [← h1,sub_eq_zero]

theorem isSemialgOn_le {ι : Type} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : IsPolyFun f) (hg : IsPolyFun g) : IsSemialgOn {x | f x ≤ g x} := by
  obtain ⟨P,hP⟩ := isPolyFun_sub hf hg
  let e := Fintype.equivFin ι
  refine isSemialg_congr (fun x => ?_) (isSemialg_le (MvPolynomial.rename e P))
  simp only [mem_ofPred_eq,MvPolynomial.eval_rename]
  have h1 := hP (x ∘ e)
  change (f (x ∘ e) - g (x ∘ e)) = MvPolynomial.eval (x ∘ e) P at h1
  rw [← h1,sub_nonpos]

theorem isSemialgOn_lt {ι : Type} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : IsPolyFun f) (hg : IsPolyFun g) : IsSemialgOn {x | f x < g x} := by
  obtain ⟨P,hP⟩ := isPolyFun_sub hf hg
  let e := Fintype.equivFin ι
  refine isSemialg_congr (fun x => ?_) (isSemialg_lt (MvPolynomial.rename e P))
  simp only [mem_ofPred_eq,MvPolynomial.eval_rename]
  have h1 := hP (x ∘ e)
  change (f (x ∘ e) - g (x ∘ e)) = MvPolynomial.eval (x ∘ e) P at h1
  rw [← h1,sub_neg]

theorem isSemialgOn_univ {ι : Type} [Fintype ι] : IsSemialgOn (univ : Set (ι → ℝ)) :=
  isSemialg_univ

theorem isSemialgOn_compl {ι : Type} [Fintype ι] {S : Set (ι → ℝ)} (hS : IsSemialgOn S) :
    IsSemialgOn Sᶜ :=
  isSemialg_compl hS

theorem isSemialgOn_inter {ι : Type} [Fintype ι] {S T : Set (ι → ℝ)}
    (hS : IsSemialgOn S) (hT : IsSemialgOn T) : IsSemialgOn (S ∩ T) :=
  isSemialg_inter hS hT

theorem isSemialgOn_union {ι : Type} [Fintype ι] {S T : Set (ι → ℝ)}
    (hS : IsSemialgOn S) (hT : IsSemialgOn T) : IsSemialgOn (S ∪ T) :=
  isSemialg_union hS hT

theorem isSemialgOn_iInter_fin {ι α : Type} [Fintype ι] [Fintype α] {S : α → Set (ι → ℝ)}
    (hS : ∀ a, IsSemialgOn (S a)) : IsSemialgOn (⋂ a, S a) := by
  refine isSemialg_congr (fun x => ?_) (isSemialg_iInter_fin hS)
  simp

theorem isSemialgOn_iUnion_fin {ι α : Type} [Fintype ι] [Fintype α] {S : α → Set (ι → ℝ)}
    (hS : ∀ a, IsSemialgOn (S a)) : IsSemialgOn (⋃ a, S a) := by
  have heq : (⋃ a, S a) = (⋂ a, (S a)ᶜ)ᶜ := by
    ext x; simp
  rw [heq]
  exact isSemialgOn_compl (isSemialgOn_iInter_fin fun a => isSemialgOn_compl (hS a))

/-- Project a semialgebraic set in `(Fin 2 ⊕ ι) → ℝ` onto `Fin 2 → ℝ`. -/
theorem isSemialgOn_proj_fin2 {ι : Type} [Fintype ι] {S : Set ((Fin 2 ⊕ ι) → ℝ)}
    (hS : IsSemialgOn S) :
    IsSemialg {p : Fin 2 → ℝ | ∃ v : ι → ℝ, Sum.elim p v ∈ S} := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eSum : (Fin 2 ⊕ ι) ≃ Fin (Fintype.card (Fin 2 ⊕ ι)) := Fintype.equivFin (Fin 2 ⊕ ι)
  let σ : Fin (2 + Fintype.card ι) ≃ Fin 2 ⊕ ι :=
    (finSumFinEquiv (m := 2) (n := Fintype.card ι)).symm.trans (Equiv.sumCongr (Equiv.refl _) e.symm)
  let S' : Set (Fin (2 + Fintype.card ι) → ℝ) := {w | w ∘ σ.symm ∈ S}
  have hS' : IsSemialg S' := by
    refine isSemialg_congr (fun w => ?_)
      (isSemialg_comp_reindex (σ.symm ∘ eSum.symm) hS)
    simp only [S',mem_ofPred_eq]
    have hcomp : (w ∘ (σ.symm ∘ eSum.symm)) ∘ eSum = w ∘ σ.symm := by
      funext a; simp [Function.comp]
    rw [hcomp]
  have hproj := isSemialg_proj_many (Fintype.card ι) hS'
  refine isSemialg_congr (fun p => ?_) hproj
  simp only [S',mem_ofPred_eq]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y ∘ e,?_⟩
    have heq : Sum.elim p (y ∘ e) = Fin.append p y ∘ σ.symm := by
      funext s
      cases s with
      | inl a =>
        change p a = Fin.append p y (Fin.castAdd (Fintype.card ι) a)
        rw [Fin.append_left]
      | inr b =>
        change y (e b) = Fin.append p y (Fin.natAdd 2 (e b))
        rw [Fin.append_right]
    rwa [heq]
  · rintro ⟨v,hv⟩
    refine ⟨v ∘ e.symm,?_⟩
    have heq : Fin.append p (v ∘ e.symm) ∘ σ.symm = Sum.elim p v := by
      funext s
      cases s with
      | inl a =>
        change Fin.append p (v ∘ e.symm) (Fin.castAdd (Fintype.card ι) a) = p a
        rw [Fin.append_left]
      | inr b =>
        change Fin.append p (v ∘ e.symm) (Fin.natAdd 2 (e b)) = v b
        rw [Fin.append_right]; simp
    rwa [heq]

end RealQE
end Weyl
