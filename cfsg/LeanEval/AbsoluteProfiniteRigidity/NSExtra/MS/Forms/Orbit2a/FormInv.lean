module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Reduce
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.OrbitDefs

/-!
# O2a: the type invariant of an adjoint-stable commutative reduced algebra

Blueprint node: O2a of `BLUEPRINT-MSForms.md` §3 ("pieces nondegenerate or paired totally
isotropic"; `ctr2a_orbits_sesq`).

For a form `B` and an adjoint-stable commutative reduced
subalgebra `C = ∏ F_i` of `Matrix ι ι K`, each primitive idempotent `e` of `C` gives a piece
`V_e = e V` with the data `(dim_K F_e, dim_K V_e, tag)`, where the tag records whether
* `V_e` is totally isotropic for `B` (`tag = 0`, a member of a pair `i ≠ π i`),
* otherwise `*` is trivial on `F_e` (`tag = 1`),
* otherwise `*` is the order-2 automorphism of `F_e` (`tag = 2`).
`formInv B C` is the multiset of these triples.  Two adjoint-stable algebras with the same
invariant are conjugate under the isometry group (`exists_isom_of_formInv_eq`, in `FormInvIsom`), and the
invariants of the `GL`-conjugates of a fixed `Z₀` take `≤ 8^n` values (`exists_formInvSet`).
Conjugation by `g : GL ι K` is the algebra automorphism `conjAlgHom g`; it preserves the
`GL`-type `pairInv` (`pairInv_map`).

## References

* M. Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76
  (1984); P. Kleidman, M. Liebeck, *The subgroup structure of the finite classical groups*,
  Chapter 4 (orthogonal decompositions of `V` into a pair-isotropic and non-degenerate parts).
* N. Nikolov, D. Segal, *On finitely generated profinite groups, I*, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- Conjugating a set of matrices by a product `a * b` is conjugating first by `b` then by `a`. -/
theorem conjSet_mul (a b : GL ι K) (r : Set (Matrix ι ι K)) :
    conjSet (a * b) r = conjSet a (conjSet b r) := by
  simp only [conjSet, Set.image_image, Units.val_mul, _root_.mul_inv_rev, Units.val_mul]
  refine Set.image_congr fun X _ => ?_
  simp only [mul_assoc]

/-- Conjugation by `g` as an algebra homomorphism of matrices. -/
def conjAlgHom (g : GL ι K) : Matrix ι ι K →ₐ[K] Matrix ι ι K where
  toFun X := (g : Matrix ι ι K) * X * (g⁻¹ : GL ι K)
  map_one' := by simp
  map_mul' X Y := by
    calc (g : Matrix ι ι K) * (X * Y) * (g⁻¹ : GL ι K)
        = (g : Matrix ι ι K) * X * ((g⁻¹ : GL ι K) * g : GL ι K) * Y * (g⁻¹ : GL ι K) := by
          simp [mul_assoc]
      _ = _ := by simp [mul_assoc]
  map_zero' := by simp
  map_add' X Y := by simp [mul_add, add_mul]
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one]

/-- The conjugate `conjSet k Z₀` of a subalgebra `Z₀` by `k : GL ι K` is (the carrier of) a
subalgebra. -/
theorem exists_subalgebra_conjSet (k : GL ι K) (Z₀ : Subalgebra K (Matrix ι ι K)) :
    ∃ C' : Subalgebra K (Matrix ι ι K), (C' : Set (Matrix ι ι K)) = conjSet k Z₀ :=
  ⟨Z₀.map (conjAlgHom k), by rw [Subalgebra.coe_map]; rfl⟩


/-- Conjugation by the identity fixes every set of matrices. -/
theorem conjSet_one (r : Set (Matrix ι ι K)) : conjSet 1 r = r := by
  simp [conjSet]

/-- Conjugates of commutative reduced algebras are commutative reduced. -/
theorem IsRedComm.of_conj {Z₀ C : Subalgebra K (Matrix ι ι K)} (hZ : IsRedComm Z₀) {h : GL ι K}
    (hC : (C : Set (Matrix ι ι K)) = conjSet h Z₀) : IsRedComm C := by
  have hmem : ∀ X, X ∈ C ↔ ∃ Y ∈ Z₀, (h : Matrix ι ι K) * Y * (h⁻¹ : GL ι K) = X := by
    intro X
    have : X ∈ (C : Set (Matrix ι ι K)) ↔ X ∈ conjSet h Z₀ := by rw [hC]
    exact this
  refine ⟨?_, ?_⟩
  · intro X hX X' hX'
    obtain ⟨Y, hY, rfl⟩ := (hmem X).1 hX
    obtain ⟨Y', hY', rfl⟩ := (hmem X').1 hX'
    have := congrArg (fun M => (h : Matrix ι ι K) * M * (h⁻¹ : GL ι K)) (hZ.1 Y hY Y' hY')
    simpa [mul_assoc] using this
  · intro X hX k hk
    obtain ⟨Y, hY, rfl⟩ := (hmem X).1 hX
    have hk' : conjAlgHom h (Y ^ k) = 0 := by rw [map_pow]; exact hk
    have : Y ^ k = 0 := by
      have := congrArg (fun M => ((h⁻¹ : GL ι K) : Matrix ι ι K) * M * (h : Matrix ι ι K)) hk'
      simpa [conjAlgHom, mul_assoc] using this
    rw [hZ.2 Y hY k this]; simp

/-- `C` is stable under the adjoint involution of `B`: every `X ∈ C` has an adjoint in `C`
(`B (X u) v = B u (Y v)`). -/
def IsStarStable {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K)
    (C : Subalgebra K (Matrix ι ι K)) : Prop :=
  ∀ X ∈ C, ∃ Y ∈ C, ∀ u v, B (X *ᵥ u) v = B u (Y *ᵥ v)

/-- `e` is a primitive (nonzero, minimal) idempotent of `C`. -/
def IsPrimIdem (C : Subalgebra K (Matrix ι ι K)) (e : Matrix ι ι K) : Prop :=
  e ∈ C ∧ e ≠ 0 ∧ e * e = e ∧ ∀ f ∈ C, f * f = f → e * f = 0 ∨ e * f = e

/-- `dim_K (e C)`: the degree of the field factor of `C` cut out by `e`. -/
noncomputable def idemFieldDim (C : Subalgebra K (Matrix ι ι K)) (e : Matrix ι ι K) : ℕ :=
  Module.finrank K (Submodule.map (LinearMap.mulLeft K e) (Subalgebra.toSubmodule C))

/-- `dim_K (e V)`. -/
noncomputable def idemMult (e : Matrix ι ι K) : ℕ :=
  Module.finrank K (LinearMap.range (Matrix.mulVecLin e))

open Classical in
/-- The tag of a primitive idempotent: `0` if `eV` is totally isotropic, `1` if the adjoint is
trivial on `eC`, `2` otherwise. -/
noncomputable def idemTag {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K)
    (C : Subalgebra K (Matrix ι ι K)) (e : Matrix ι ι K) : ℕ :=
  if ∀ u v, B (e *ᵥ u) (e *ᵥ v) = 0 then 0
  else if ∀ x ∈ C, ∀ u v, B (x *ᵥ (e *ᵥ u)) (e *ᵥ v) = B (e *ᵥ u) (x *ᵥ (e *ᵥ v)) then 1
  else 2

open Classical in
/-- The multiset of `(dim_K F_e, dim_K V_e, tag)` over the primitive idempotents `e` of `C`. -/
noncomputable def formInv {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K)
    (C : Subalgebra K (Matrix ι ι K)) : Multiset (ℕ × ℕ × ℕ) :=
  ((Finset.univ : Finset (Matrix ι ι K)).filter (IsPrimIdem C)).val.map
    fun e => (idemFieldDim C e, idemMult e, idemTag B C e)

open Classical in
/-- The multiset of `(dim_K F_e, dim_K V_e)` over the primitive idempotents `e` of `C`. -/
noncomputable def pairInv (C : Subalgebra K (Matrix ι ι K)) : Multiset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Matrix ι ι K)).filter (IsPrimIdem C)).val.map
    fun e => (idemFieldDim C e, idemMult e)

/-- Forgetting the tag in `formInv B C` gives the `GL`-type `pairInv C`. -/
theorem map_formInv {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K)
    (C : Subalgebra K (Matrix ι ι K)) :
    (formInv B C).map (fun t => (t.1, t.2.1)) = pairInv C := by
  classical
  unfold formInv pairInv
  rw [Multiset.map_map]
  rfl

/-- The tag of an idempotent is `0`, `1` or `2`. -/
theorem idemTag_lt {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K)
    (C : Subalgebra K (Matrix ι ι K)) (e : Matrix ι ι K) : idemTag B C e < 3 := by
  unfold idemTag
  split_ifs <;> omega

/-- Every triple in `formInv B C` has tag `< 3`. -/
theorem formInv_tag_lt {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K)
    (C : Subalgebra K (Matrix ι ι K)) : ∀ t ∈ formInv B C, t.2.2 < 3 := by
  classical
  intro t ht
  obtain ⟨e, -, rfl⟩ := Multiset.mem_map.1 ht
  exact idemTag_lt B C e

/-- Distinct primitive idempotents of a commutative algebra are orthogonal. -/
theorem IsPrimIdem.mul_eq_zero {C : Subalgebra K (Matrix ι ι K)} (hC : IsRedComm C)
    {e f : Matrix ι ι K} (he : IsPrimIdem C e) (hf : IsPrimIdem C f) (hne : e ≠ f) :
    e * f = 0 := by
  rcases he.2.2.2 f hf.1 hf.2.2.1 with h | h
  · exact h
  · exfalso
    rcases hf.2.2.2 e he.1 he.2.2.1 with h' | h'
    · rw [hC.1 f hf.1 e he.1] at h'
      rw [h'] at h
      exact he.2.1 h.symm
    · rw [hC.1 f hf.1 e he.1] at h'
      exact hne (h.symm.trans h')

open Classical in
/-- A commutative algebra has at most `n` primitive idempotents. -/
theorem card_prim_le {C : Subalgebra K (Matrix ι ι K)} (hC : IsRedComm C) :
    ((Finset.univ : Finset (Matrix ι ι K)).filter (IsPrimIdem C)).card ≤ Fintype.card ι := by
  classical
  set S := (Finset.univ : Finset (Matrix ι ι K)).filter (IsPrimIdem C) with hS
  have hmem : ∀ e : S, IsPrimIdem C e.1 := fun e => by
    exact (Finset.mem_filter.1 e.2).2
  have hex : ∀ e : S, ∃ u, e.1 *ᵥ u ≠ 0 := fun e => by
    by_contra hcon
    push Not at hcon
    apply (hmem e).2.1
    ext i j
    have := congr_fun (hcon (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  choose u hu using hex
  have hli : LinearIndependent K (fun e : S => e.1 *ᵥ u e) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 := congrArg (fun w => (i.1 : Matrix ι ι K) *ᵥ w) hg
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_zero] at h1
    rw [Finset.sum_eq_single i] at h1
    · rw [Matrix.mulVec_mulVec, (hmem i).2.2.1] at h1
      exact (smul_eq_zero.1 h1).resolve_right (hu i)
    · intro j _ hji
      rw [Matrix.mulVec_mulVec, (hmem i).mul_eq_zero hC (hmem j)
        (fun h => hji (Subtype.ext h.symm)), Matrix.zero_mulVec, smul_zero]
    · intro h; exact absurd hi h
  simpa using hli.fintype_card_le_finrank

section conj

variable (g : GL ι K)

/-- `conjAlgHom g X = g * X * g⁻¹` (definitional). -/
theorem conjAlgHom_apply (X : Matrix ι ι K) :
    conjAlgHom g X = (g : Matrix ι ι K) * X * (g⁻¹ : GL ι K) := rfl

/-- Conjugation by `g` is injective on matrices. -/
theorem conjAlgHom_injective : Function.Injective (conjAlgHom g) := by
  intro X Y h
  have := congrArg (fun M => ((g⁻¹ : GL ι K) : Matrix ι ι K) * M * (g : Matrix ι ι K)) h
  simpa [conjAlgHom_apply, mul_assoc] using this

/-- Conjugation by `g` carries primitive idempotents of `Z` bijectively to primitive idempotents of
the conjugate algebra `Z.map (conjAlgHom g)`. -/
theorem isPrimIdem_map_iff (Z : Subalgebra K (Matrix ι ι K)) (e : Matrix ι ι K) :
    IsPrimIdem (Z.map (conjAlgHom g)) (conjAlgHom g e) ↔ IsPrimIdem Z e := by
  have hi := conjAlgHom_injective g
  have hmem : ∀ X, conjAlgHom g X ∈ Z.map (conjAlgHom g) ↔ X ∈ Z := fun X =>
    ⟨fun h => by
      obtain ⟨Y, hY, hYX⟩ := Subalgebra.mem_map.1 h
      exact hi hYX ▸ hY, fun h => Subalgebra.mem_map.2 ⟨X, h, rfl⟩⟩
  have hidem : ∀ X, conjAlgHom g X * conjAlgHom g X = conjAlgHom g X ↔ X * X = X := fun X => by
    rw [← map_mul, hi.eq_iff]
  unfold IsPrimIdem
  rw [hmem, hidem, Ne, Ne, map_eq_zero_iff _ hi]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro H f hf hff
    have := H (conjAlgHom g f) (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩) ((hidem f).2 hff)
    rwa [← map_mul, ← map_zero (conjAlgHom g), hi.eq_iff, hi.eq_iff] at this
  · intro H f hf hff
    obtain ⟨f', hf', rfl⟩ := Subalgebra.mem_map.1 hf
    have := H f' hf' ((hidem f').1 hff)
    rwa [← map_mul, ← map_zero (conjAlgHom g), hi.eq_iff, hi.eq_iff]

/-- The degree `dim_K (e C)` of the field factor is invariant under conjugation by `g`. -/
theorem idemFieldDim_map (Z : Subalgebra K (Matrix ι ι K)) (e : Matrix ι ι K) :
    idemFieldDim (Z.map (conjAlgHom g)) (conjAlgHom g e) = idemFieldDim Z e := by
  unfold idemFieldDim
  have h1 : Subalgebra.toSubmodule (Z.map (conjAlgHom g)) =
      Submodule.map (conjAlgHom g).toLinearMap (Subalgebra.toSubmodule Z) := by
    ext X; simp
  have h2 : Submodule.map (LinearMap.mulLeft K (conjAlgHom g e))
        (Submodule.map (conjAlgHom g).toLinearMap (Subalgebra.toSubmodule Z)) =
      Submodule.map (conjAlgHom g).toLinearMap
        (Submodule.map (LinearMap.mulLeft K e) (Subalgebra.toSubmodule Z)) := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    ext X
    simp [map_mul]
  rw [h1, h2]
  exact ((Submodule.equivMapOfInjective _ (conjAlgHom_injective g) _).finrank_eq).symm

/-- The dimension `dim_K (e V)` is invariant under conjugation by `g`. -/
theorem idemMult_conj (e : Matrix ι ι K) :
    idemMult (conjAlgHom g e) = idemMult e := by
  unfold idemMult
  have hinj : Function.Injective (Matrix.mulVecLin (g : Matrix ι ι K)) := by
    intro v w h
    have := congrArg (fun x => ((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ x) h
    simpa [Matrix.mulVec_mulVec] using this
  have : LinearMap.range (Matrix.mulVecLin (conjAlgHom g e)) =
      Submodule.map (Matrix.mulVecLin (g : Matrix ι ι K))
        (LinearMap.range (Matrix.mulVecLin e)) := by
    ext w
    simp only [LinearMap.mem_range, Submodule.mem_map, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨e *ᵥ ((g⁻¹ : GL ι K) *ᵥ v), ⟨_, rfl⟩, ?_⟩
      simp [conjAlgHom_apply, Matrix.mulVec_mulVec, mul_assoc]
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨(g : Matrix ι ι K) *ᵥ v, ?_⟩
      simp [conjAlgHom_apply, Matrix.mulVec_mulVec, mul_assoc]
  rw [this]
  exact ((Submodule.equivMapOfInjective _ hinj _).finrank_eq).symm

open Classical in
/-- The `GL`-type `pairInv` (multiset of `(dim_K F_e, dim_K V_e)`) is a conjugation invariant. -/
theorem pairInv_map (Z : Subalgebra K (Matrix ι ι K)) :
    pairInv (Z.map (conjAlgHom g)) = pairInv Z := by
  unfold pairInv
  have : (Finset.univ : Finset (Matrix ι ι K)).filter (IsPrimIdem (Z.map (conjAlgHom g))) =
      ((Finset.univ : Finset (Matrix ι ι K)).filter (IsPrimIdem Z)).map
        ⟨conjAlgHom g, conjAlgHom_injective g⟩ := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hX
      obtain ⟨Y, hY, rfl⟩ := Subalgebra.mem_map.1 hX.1
      exact ⟨Y, (isPrimIdem_map_iff g Z Y).1 hX, rfl⟩
    · rintro ⟨Y, hY, rfl⟩
      exact (isPrimIdem_map_iff g Z Y).2 hY
  rw [this, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun e _ => ?_
  simp [Function.comp, idemFieldDim_map, idemMult_conj]

end conj

/-- Combinatorial count: the multisets of triples whose first two components give the list `l` and
whose third components are `< 3` lie in a finset of at most `3 ^ l.length` multisets. -/
theorem exists_finset_multiset_of_map_eq (l : List (ℕ × ℕ)) :
    ∃ T : Finset (Multiset (ℕ × ℕ × ℕ)), T.card ≤ 3 ^ l.length ∧
      ∀ M : Multiset (ℕ × ℕ × ℕ), M.map (fun t => (t.1, t.2.1)) = (l : Multiset (ℕ × ℕ)) →
        (∀ t ∈ M, t.2.2 < 3) → M ∈ T := by
  induction l with
  | nil =>
    refine ⟨{0}, by simp, ?_⟩
    intro M hM _
    simpa using hM
  | cons a l ih =>
    obtain ⟨T', hc, hT'⟩ := ih
    refine ⟨(Finset.range 3 ×ˢ T').image fun p => ((a.1, a.2, p.1) ::ₘ p.2), ?_, ?_⟩
    · calc _ ≤ (Finset.range 3 ×ˢ T').card := Finset.card_image_le
        _ = 3 * T'.card := by simp
        _ ≤ 3 * 3 ^ l.length := Nat.mul_le_mul_left _ hc
        _ = _ := by rw [List.length_cons]; ring
    · intro M hM htag
      have ha : a ∈ M.map (fun t => (t.1, t.2.1)) := by rw [hM]; simp
      obtain ⟨t, ht, hta⟩ := Multiset.mem_map.1 ha
      obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem ht
      rw [Multiset.map_cons, hta] at hM
      have hM' : M'.map (fun t => (t.1, t.2.1)) = (l : Multiset (ℕ × ℕ)) := by
        rw [← Multiset.cons_coe] at hM
        exact (Multiset.cons_inj_right _).1 hM
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
      refine ⟨(t.2.2, M'), ⟨htag t (Multiset.mem_cons_self _ _),
        hT' M' hM' (fun s hs => htag s (Multiset.mem_cons_of_mem hs))⟩, ?_⟩
      have : t = (a.1, a.2, t.2.2) := by
        obtain ⟨t1, t2, t3⟩ := t
        obtain ⟨a1, a2⟩ := a
        simp only [Prod.mk.injEq] at hta ⊢
        exact ⟨hta.1, hta.2, trivial⟩
      simp only
      rw [← this]

/-- **Few invariants.**  The invariants `formInv B C` of the `GL`-conjugates `C` of a fixed
commutative reduced `Z₀` lie in a finite set of at most `8^n` multisets.  (The `GL`-type `pairInv`
is a conjugation invariant (`pairInv_map`) and fixes the first two components; the third
components (tags) are `< 3`, which leaves `≤ 3 ^ #(idempotents) ≤ 3 ^ n ≤ 8 ^ n` possibilities.) -/
theorem exists_formInvSet {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K)
    {Z₀ : Subalgebra K (Matrix ι ι K)} (hZ₀ : IsRedComm Z₀) :
    ∃ T : Finset (Multiset (ℕ × ℕ × ℕ)), T.card ≤ 8 ^ Fintype.card ι ∧
      ∀ (h : GL ι K) (C : Subalgebra K (Matrix ι ι K)),
        (C : Set (Matrix ι ι K)) = conjSet h Z₀ → formInv B C ∈ T := by
  classical
  obtain ⟨T, hTc, hT⟩ := exists_finset_multiset_of_map_eq (pairInv Z₀).toList
  refine ⟨T, hTc.trans ?_, fun h C hC => ?_⟩
  · have hlen : (pairInv Z₀).toList.length ≤ Fintype.card ι := by
      rw [Multiset.length_toList]
      unfold pairInv
      rw [Multiset.card_map]
      exact card_prim_le hZ₀
    exact (Nat.pow_le_pow_right (by norm_num) hlen).trans (Nat.pow_le_pow_left (by norm_num) _)
  · have hCeq : C = Z₀.map (conjAlgHom h) :=
      SetLike.coe_injective (by rw [hC, Subalgebra.coe_map]; rfl)
    apply hT _ _ (formInv_tag_lt B C)
    rw [Multiset.coe_toList, map_formInv, hCeq, pairInv_map]

end NikolovSegal.MS.Forms
