module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.StarIdem
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.FixedPiece
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.PairPiece
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.IdemEquiv

/-!
# O2a: same invariant implies isometry-conjugate

Blueprint node: O2a of `BLUEPRINT-MSForms.md` §3 (the step "two adjoint-stable centres with the same
`formInv` are conjugate by an isometry"; `exists_isom_of_formInv_eq`).

Assembly of `exists_isom_of_formInv_eq` from the structure of `*` on the primitive idempotents
(`StarIdem`), the piece classifications (`FixedPiece`, `PairPiece`), the equivariant matching
(`IdemEquiv`) and the gluing `exists_isom_of_pieces` (`PieceIso`).  The auxiliary sections are:
leaders of the orbits of the involution `π` (`IsLeader`, `sum_leaders`), the idempotent of an
orbit (`pieceIdem`), and the star involution on the primitive idempotents
(`exists_star_involution`, `label_star`, `label_multiset`).

## References

* M. Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76
  (1984); P. Kleidman, M. Liebeck, *The subgroup structure of the finite classical groups*,
  Chapter 4.
* N. Nikolov, D. Segal, *On finitely generated profinite groups, I*, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

section Leaders

variable {α : Type*} [Fintype α] (π : α → α) (idx : α → ℕ)

/-- A leader of a `π`-orbit: a fixed point, or the element of the pair with smaller `idx`. -/
def IsLeader (a : α) : Prop := π a = a ∨ idx a < idx (π a)

variable {π idx}

/-- If both `a` and `π a` are leaders of their `π`-orbit (`π` an involution), then `a` is a fixed
point of `π`. -/
theorem isLeader_and_isLeader (hπ : ∀ a, π (π a) = a) {a : α} (h1 : IsLeader π idx a)
    (h2 : IsLeader π idx (π a)) : π a = a := by
  rcases h1 with h1 | h1
  · exact h1
  · rcases h2 with h2 | h2
    · rw [hπ] at h2; exact h2.symm
    · rw [hπ] at h2; omega

/-- For an involution `π` and an injective index `idx`, at least one of `a` and `π a` is a leader. -/
theorem isLeader_or (hπ : ∀ a, π (π a) = a) (hidx : Function.Injective idx) (a : α) :
    IsLeader π idx a ∨ IsLeader π idx (π a) := by
  by_cases h : π a = a
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (idx a) (idx (π a)) with h1 | h1 | h1
    · exact Or.inl (Or.inr h1)
    · exact absurd (hidx h1).symm h
    · exact Or.inr (Or.inr (by rwa [hπ]))

/-- Summing over a finite type with an involution `π` equals summing over the leaders `i` of `f i + f
(π i)` (with `f (π i)` omitted for fixed points). -/
theorem sum_leaders {M : Type*} [AddCommMonoid M] [DecidableEq α] [Fintype {a // IsLeader π idx a}] (hπ : ∀ a, π (π a) = a)
    (hidx : Function.Injective idx) (f : α → M) :
    ∑ a, f a = ∑ i : {a // IsLeader π idx a}, (f i + if π i = i then 0 else f (π i)) := by
  classical
  rw [Finset.sum_add_distrib]
  have hs : ∀ g : α → M, ∑ i : {a // IsLeader π idx a}, g i =
      ∑ a ∈ Finset.univ.filter (IsLeader π idx), g a := fun g =>
    (Finset.sum_subtype (Finset.univ.filter (IsLeader π idx)) (p := IsLeader π idx)
      (by simp) g).symm
  rw [hs f, hs (fun a => if π a = a then 0 else f (π a))]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IsLeader π idx) f]
  congr 1
  have hite : ∀ a, (if π a = a then (0 : M) else f (π a)) = if ¬ π a = a then f (π a) else 0 :=
    fun a => by split_ifs <;> simp_all
  simp_rw [hite]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' π π ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    refine ⟨?_, ?_⟩
    · rcases isLeader_or hπ hidx a with h | h
      · exact absurd h ha
      · exact h
    · intro h; apply ha; rw [hπ] at h; exact Or.inl h.symm
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    intro hL
    exact hb.2 (isLeader_and_isLeader hπ hb.1 hL)
  · intro a _; exact hπ a
  · intro a _; exact hπ a
  · intro a _; rw [hπ]

end Leaders

section PieceIdem

variable {α : Type*} [Fintype α] [DecidableEq α] {idx : α → ℕ} (π : α → α) (E : α → Matrix ι ι K)

/-- The idempotent of the `π`-orbit of `a`: `E a + E (π a)` (or just `E a` for a fixed point). -/
def pieceIdem (a : α) : Matrix ι ι K := E a + if π a = a then 0 else E (π a)

variable {π E}

/-- `pieceIdem π E a` is idempotent when the `E a` are pairwise orthogonal idempotents and `π` is an
involution. -/
theorem pieceIdem_mul_self (hπ : ∀ a, π (π a) = a) (hi : ∀ a, E a * E a = E a)
    (ho : ∀ a b, a ≠ b → E a * E b = 0) (a : α) :
    pieceIdem π E a * pieceIdem π E a = pieceIdem π E a := by
  by_cases h : π a = a
  · simp [pieceIdem, h, hi a]
  · have h' : a ≠ π a := fun e => h e.symm
    simp only [pieceIdem, h, if_false, add_mul, mul_add, hi, ho _ _ h', ho _ _ h, add_zero,
      zero_add]
  
/-- The orbit idempotents `pieceIdem π E a`, `pieceIdem π E b` of two distinct leaders are orthogonal. -/
theorem pieceIdem_orth (hπ : ∀ a, π (π a) = a) (hidx : Function.Injective idx)
    (ho : ∀ a b, a ≠ b → E a * E b = 0) {a b : α} (hab : a ≠ b)
    (ha : IsLeader π idx a) (hb : IsLeader π idx b) :
    pieceIdem π E a * pieceIdem π E b = 0 := by
  have h1 : a ≠ π b := by
    intro h
    by_cases hb' : π b = b
    · exact hab (h.trans hb')
    · have : IsLeader π idx (π b) := h ▸ ha
      exact hb' (isLeader_and_isLeader hπ hb this)
  have h2 : π a ≠ b := by
    intro h
    by_cases ha' : π a = a
    · exact hab (ha'.symm.trans h)
    · have : IsLeader π idx (π a) := h ▸ hb
      exact ha' (isLeader_and_isLeader hπ ha this)
  have h3 : π a ≠ π b := fun h => hab (by simpa [hπ] using congrArg π h)
  unfold pieceIdem
  split_ifs <;> simp [add_mul, mul_add, ho _ _ hab, ho _ _ h1, ho _ _ h2, ho _ _ h3]

/-- `pieceIdem π E a` lies in the algebra `C` if all the `E a` do. -/
theorem pieceIdem_mem {C : Subalgebra K (Matrix ι ι K)} (hE : ∀ a, E a ∈ C) (a : α) :
    pieceIdem π E a ∈ C := by
  unfold pieceIdem
  split_ifs
  · simpa using hE a
  · exact C.add_mem (hE a) (hE _)

/-- `pieceIdem π E a` is self-adjoint for `B` if `E (π a)` is an adjoint of `E a` for each `a`. -/
theorem pieceIdem_adj {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hπ : ∀ a, π (π a) = a) (ha : ∀ a, IsAdj B (E a) (E (π a))) (a : α) :
    IsAdj B (pieceIdem π E a) (pieceIdem π E a) := by
  unfold pieceIdem
  split_ifs with h
  · simpa [h] using ha a
  · intro u v
    have h1 := ha a u v
    have h2 := ha (π a) u v
    rw [hπ] at h2
    simp only [add_mulVec, map_add, LinearMap.add_apply]
    rw [h1, h2]
    abel

end PieceIdem

section Star

variable {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K} {C : Subalgebra K (Matrix ι ι K)}

/-- The adjoint involution on the primitive idempotents. -/
theorem exists_star_involution (hB : IsSymmForm B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    (hC : IsRedComm C) (s : IsStarStable B C) :
    ∃ π : {e // e ∈ primIdems C} → {e // e ∈ primIdems C},
      (∀ a, π (π a) = a) ∧ ∀ a, IsAdj B a.1 (π a).1 := by
  obtain ⟨ε, hε⟩ := id hB
  choose f hf using fun a : {e // e ∈ primIdems C} =>
    exists_adj_primIdem hB hnd hC s (mem_primIdems.1 a.2)
  refine ⟨fun a => ⟨f a, mem_primIdems.2 (hf a).1⟩, fun a => ?_, fun a => (hf a).2⟩
  apply Subtype.ext
  exact IsAdj.unique hB hnd (hf ⟨f a, mem_primIdems.2 (hf a).1⟩).2 ((hf a).2.symm hε)

/-- Tag `≠ 0` iff self-adjoint; and the labels `(d, m, tag)` are `π`-invariant. -/
theorem label_star (hB : IsSymmForm B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    (hC : IsRedComm C) (s : IsStarStable B C)
    {π : {e // e ∈ primIdems C} → {e // e ∈ primIdems C}} (hπ : ∀ a, π (π a) = a)
    (ha : ∀ a, IsAdj B a.1 (π a).1) :
    (∀ a, π a = a ↔ idemTag B C a.1 ≠ 0) ∧
    ∀ a, (idemFieldDim C (π a).1, idemMult (π a).1, idemTag B C (π a).1) =
      (idemFieldDim C a.1, idemMult a.1, idemTag B C a.1) := by
  have key : ∀ a, π a = a ↔ idemTag B C a.1 ≠ 0 := by
    intro a
    have := idemTag_eq_zero_iff hB hnd hC s (mem_primIdems.1 a.2) (mem_primIdems.1 (π a).2) (ha a)
    rw [Ne, this, not_not, Subtype.ext_iff]
  refine ⟨key, fun a => ?_⟩
  obtain ⟨hd, hm⟩ := idemInv_adj hB hnd hC s (mem_primIdems.1 a.2) (mem_primIdems.1 (π a).2) (ha a)
  by_cases h : π a = a
  · rw [h]
  · have h1 : idemTag B C a.1 = 0 := by
      by_contra h'; exact h ((key a).2 h')
    have h2 : idemTag B C (π a).1 = 0 := by
      by_contra h'
      have := (key (π a)).2 h'
      rw [hπ] at this
      exact h this.symm
    rw [h1, h2, ← hd, ← hm]

/-- The multiset of labels `(dim F_e, dim V_e, tag)` over the primitive idempotents of `C`, as an
indexed multiset, is `formInv B C`. -/
theorem label_multiset {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K)
    (C : Subalgebra K (Matrix ι ι K)) :
    (Finset.univ : Finset {e // e ∈ primIdems C}).val.map
      (fun a => (idemFieldDim C a.1, idemMult a.1, idemTag B C a.1)) = formInv B C := by
  rw [formInv_eq_map]
  calc _ = Multiset.map (fun e : Matrix ι ι K => (idemFieldDim C e, idemMult e, idemTag B C e))
        (Multiset.map Subtype.val (Finset.univ : Finset {e // e ∈ primIdems C}).val) := by
        rw [Multiset.map_map]; rfl
    _ = _ := by rw [Finset.univ_eq_attach, Finset.attach_val, Multiset.attach_map_val]

end Star

/-- **Same invariant ⇒ conjugate under the isometry group.**  Two adjoint-stable commutative
reduced subalgebras with the same `formInv` are conjugate by an isometry of `B`.
Proof idea: `*` permutes the primitive idempotents by an involution `π` and `V_e ⟂ V_f` unless
`f = π e`; tag `0` pieces are totally isotropic and paired with a partner of the same type (the
pairing is perfect, unique up to `C_GL(C)`); tag `1`/`2` pieces carry `B|V_e = Tr∘h_e` with
`h_e` an `F_e`-form, unique up to isometry (`FormsWitt`); match the pieces. -/
theorem exists_isom_of_formInv_eq {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {C₁ C₂ : Subalgebra K (Matrix ι ι K)} (h₁ : IsRedComm C₁) (h₂ : IsRedComm C₂)
    (s₁ : IsStarStable B C₁) (s₂ : IsStarStable B C₂) (hinv : formInv B C₁ = formInv B C₂) :
    ∃ g ∈ isomGL B, conjSet g (C₁ : Set (Matrix ι ι K)) = (C₂ : Set (Matrix ι ι K)) := by
  classical
  obtain ⟨π₁, hπ₁, ha₁⟩ := exists_star_involution hB.isSymmForm hnd h₁ s₁
  obtain ⟨π₂, hπ₂, ha₂⟩ := exists_star_involution hB.isSymmForm hnd h₂ s₂
  obtain ⟨hk₁, hl₁⟩ := label_star hB.isSymmForm hnd h₁ s₁ hπ₁ ha₁
  obtain ⟨hk₂, hl₂⟩ := label_star hB.isSymmForm hnd h₂ s₂ hπ₂ ha₂
  obtain ⟨φ, hφl, hφπ⟩ := exists_equivariant_equiv (fun x : ℕ × ℕ × ℕ => x.2.2 ≠ 0) π₁ π₂ hπ₁ hπ₂
    (fun a => (idemFieldDim C₁ a.1, idemMult a.1, idemTag B C₁ a.1))
    (fun b => (idemFieldDim C₂ b.1, idemMult b.1, idemTag B C₂ b.1))
    hl₁ hl₂ hk₁ hk₂ (by rw [label_multiset, label_multiset]; exact hinv)
  let α := {e // e ∈ primIdems C₁}
  let idx : α → ℕ := fun a => (Fintype.equivFin α a : ℕ)
  have hidx : Function.Injective idx := fun a b h => (Fintype.equivFin α).injective (Fin.ext h)
  have prim₁ : ∀ a : α, IsPrimIdem C₁ a.1 := fun a => mem_primIdems.1 a.2
  have prim₂ : ∀ b : {e // e ∈ primIdems C₂}, IsPrimIdem C₂ b.1 := fun b => mem_primIdems.1 b.2
  have ho₁ : ∀ a b : α, a ≠ b → (fun a : α => a.1) a * (fun a : α => a.1) b = 0 :=
    fun a b hab => IsPrimIdem.mul_eq_zero h₁ (prim₁ a) (prim₁ b) (fun h => hab (Subtype.ext h))
  have ho₂ : ∀ a b : α, a ≠ b → (fun a : α => (φ a).1) a * (fun a : α => (φ a).1) b = 0 :=
    fun a b hab => IsPrimIdem.mul_eq_zero h₂ (prim₂ _) (prim₂ _)
      (fun h => hab (φ.injective (Subtype.ext h)))
  have hsum₁ : ∑ a : α, (fun a : α => a.1) a = 1 := by
    rw [← sum_primIdems h₁]; exact Finset.sum_coe_sort (primIdems C₁) (fun e => e)
  have hsum₂ : ∑ a : α, (fun a : α => (φ a).1) a = 1 := by
    rw [← sum_primIdems h₂, ← Finset.sum_coe_sort (primIdems C₂) (fun e => e)]
    exact Equiv.sum_comp φ (fun b => b.1)
  have hp : ∀ i : {a : α // IsLeader π₁ idx a}, ∃ g, PieceIso B C₁ C₂
      (pieceIdem π₁ (fun a : α => a.1) i) (pieceIdem π₁ (fun a : α => (φ a).1) i) g := by
    rintro ⟨a, -⟩
    have lab := hφl a
    simp only [Prod.mk.injEq] at lab
    obtain ⟨hd, hm, ht⟩ := lab
    by_cases h : π₁ a = a
    · have e1 : pieceIdem π₁ (fun a : α => a.1) a = a.1 := by simp [pieceIdem, h]
      have e2 : pieceIdem π₁ (fun a : α => (φ a).1) a = (φ a).1 := by simp [pieceIdem, h]
      have h2 : π₂ (φ a) = φ a := by rw [← hφπ, h]
      have a1 : IsAdj B a.1 a.1 := by simpa [h] using ha₁ a
      have a2 : IsAdj B (φ a).1 (φ a).1 := by simpa [h2] using ha₂ (φ a)
      rw [e1, e2]
      exact exists_pieceIso_fixed hB hnd h₁ h₂ s₁ s₂ (prim₁ a) (prim₂ (φ a)) a1 a2 hd.symm
        hm.symm ht.symm
    · have e1 : pieceIdem π₁ (fun a : α => a.1) a = a.1 + (π₁ a).1 := by simp [pieceIdem, h]
      have e2 : pieceIdem π₁ (fun a : α => (φ a).1) a = (φ a).1 + (φ (π₁ a)).1 := by
        simp [pieceIdem, h]
      have a2 : IsAdj B (φ a).1 (φ (π₁ a)).1 := by rw [hφπ]; exact ha₂ (φ a)
      rw [e1, e2]
      exact exists_pieceIso_pair hB.isSymmForm hnd h₁ h₂ s₁ s₂ (prim₁ a) (prim₁ (π₁ a)) (prim₂ (φ a))
        (prim₂ (φ (π₁ a))) (ha₁ a) a2 (fun e => h (Subtype.ext e))
        (fun e => h (φ.injective (Subtype.ext e))) hd.symm hm.symm
  choose g hg using hp
  exact exists_isom_of_pieces (I := {a : α // IsLeader π₁ idx a}) h₂.1 (fun i => pieceIdem π₁ (fun a : α => a.1) i)
    (fun i => pieceIdem π₁ (fun a : α => (φ a).1) i) g
    (fun i => pieceIdem_mem (fun a => (prim₁ a).1) i)
    (fun i => pieceIdem_mul_self hπ₁ (fun a => (prim₁ a).2.2.1) ho₁ i)
    (fun i j hij => pieceIdem_orth hπ₁ hidx ho₁ (fun h => hij (Subtype.ext h)) i.2 j.2)
    ((sum_leaders hπ₁ hidx (fun a : α => a.1)).symm.trans hsum₁)
    (fun i => pieceIdem_adj hπ₁ ha₁ i)
    (fun i => pieceIdem_mem (fun a => (prim₂ (φ a)).1) i)
    (fun i => pieceIdem_mul_self hπ₁ (fun a => (prim₂ (φ a)).2.2.1) ho₂ i)
    (fun i j hij => pieceIdem_orth hπ₁ hidx ho₂ (fun h => hij (Subtype.ext h)) i.2 j.2)
    ((sum_leaders hπ₁ hidx (fun a : α => (φ a).1)).symm.trans hsum₂)
    (fun i => pieceIdem_adj hπ₁ (fun a => by rw [hφπ]; exact ha₂ (φ a)) i) hg
end NikolovSegal.MS.Forms
