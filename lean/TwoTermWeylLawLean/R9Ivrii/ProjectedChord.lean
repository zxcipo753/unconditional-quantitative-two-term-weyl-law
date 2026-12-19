module
public import TwoTermWeylLawLean.R9Ivrii.GraphProjection
public import TwoTermWeylLawLean.R9Ivrii.GraphChord

/-! ## Equality of the null projections forces equality of the two contacts -/

public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {n : ℕ} {M N : Type} [Field M] [Field N]
    {a b : Axis n} {z : M} {x y : Axis n → M}

theorem projected_null (f g : M →+* N) (hab : a ≠ b) (hz : z ^ 2 = -1)
    (he : f z = g z) (hp : ∀ i, f (lightFront z a b x i) = g (lightFront z a b y i)) :
    ∑ k, (f (x k) - g (y k)) ^ 2 = 0 := by
  let v := fun k => f (x k) - g (y k)
  have h (k : Axis n) (ha : k ≠ a) (hb : k ≠ b) : v k = 0 :=
    sub_eq_zero.mpr (hp (.inr ⟨k,ha,hb⟩))
  have hh : f (x b - z * x a) = g (y b - z * y a) := hp (.inl ())
  rw [map_sub,map_sub,map_mul,map_mul,← he] at hh
  have hv : v b = f z * v a := by
    unfold v
    rw [mul_sub]
    linear_combination hh
  change ∑ k, v k ^ 2 = 0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩)]
  have h0 : ∑ k ∈ (Finset.univ.erase a).erase b, v k ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    obtain ⟨hb,hk⟩ := Finset.mem_erase.mp hk
    rw [h _ (Finset.mem_erase.mp hk).1 hb,zero_pow (by decide)]
  rw [h0,add_zero,hv,mul_pow,← map_pow,hz,map_neg,map_one,neg_one_mul,add_neg_cancel]

variable {L : Type} [Field L] {G H : Graph n} {p r : V n}
    {ι : R n →+* L} {E : Subfield L} {D : Fin n → Derivation ℤ L L}

theorem ChordSquare.projected [CharZero N] (h : ChordSquare ι E G H p r)
    (hinj : Function.Injective ι) (hh : H.Incident r)
    (hd : H.Derivatives ι E r D) (hk : (G.markField ι E p).toSubfield ≤ stationary D)
    (hc : ∀ t ∈ H.markField ι E r, (∀ i, D i t = 0) → t ∈ E)
    (j : L →+* M) (hab : a ≠ b) (hz : z ^ 2 = -1)
    (f g : M →+* N) (he : ∀ t ∈ imaginaryBase E j z, f t = g t)
    (hp : ∀ i, f (lightFront z a b (fun k => j (ι (r k))) i) =
      g (lightFront z a b (fun k => j (ι (p k))) i)) :
    (∀ k, f (j (ι (r k))) = g (j (ι (p k)))) ∧ n ≤ 1 := by
  have ht := h.test hh hd hk hc (f.comp j) (g.comp j)
    (fun t ht => he _ (le_insertRoot _ _ (Subfield.mem_map.mpr ⟨t,ht,rfl⟩)))
  have hv := projected_null f g hab hz (he z (root_mem _ _)) hp
  obtain ⟨h0,hn⟩ := real_graph_test hinj hh hd _ ht hv
  exact ⟨fun k => sub_eq_zero.mp (h0 k),hn⟩

end Ivrii.Formal
