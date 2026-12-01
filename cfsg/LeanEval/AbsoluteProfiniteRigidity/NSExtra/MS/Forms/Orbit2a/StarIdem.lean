module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.FormInv
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.PieceIso
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Adjoint

/-!
# O2a: the adjoint involution on the primitive idempotents of an adjoint-stable `C`

For a nondegenerate alternating/hermitian `B` and an adjoint-stable commutative reduced
subalgebra `C`, the adjoint `e ↦ e*` permutes the primitive idempotents of `C` by an
involution `π`; `1 = ∑ e`; `B (e u) (f v) = 0` unless `f = π e`; tag `0` means `π e ≠ e`; and
`(d, m)` is `π`-invariant.  (Task.)

`BLUEPRINT-MSForms.md` §3, orbit count O2a (shared by the sesquilinear and quadratic kinds).

## Main definitions and results

* `primIdems C`, `mem_primIdems`, `sum_primIdems`, `exists_primIdem_le` : primitive idempotents of a
  commutative reduced `C`, which sum to `1`, and every nonzero idempotent lies above one.
* `IsAdj.mul`, `IsAdj.unique`, `exists_adj_primIdem` : uniqueness and existence of adjoints; the
  adjoint of a primitive idempotent is a primitive idempotent.
* `idemMult_le_of_adj`, `idemFieldDim_le_of_adj`, `idemInv_adj` : adjoint idempotents have the same
  invariants `(d, m)` (counting via `finrank_le_of_pairing`).
* `idemTag_eq_zero_iff` : tag `0` means exactly `π e ≠ e`.
* `formInv_eq_map` : `formInv` as a map over `primIdems`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

open Classical in
/-- The set of primitive idempotents of `C`. -/
noncomputable def primIdems (C : Subalgebra K (Matrix ι ι K)) : Finset (Matrix ι ι K) :=
  (Finset.univ : Finset (Matrix ι ι K)).filter (IsPrimIdem C)

/-- Membership in `primIdems C` is `IsPrimIdem C`. -/
theorem mem_primIdems {C : Subalgebra K (Matrix ι ι K)} {e : Matrix ι ι K} :
    e ∈ primIdems C ↔ IsPrimIdem C e := by
  classical
  simp [primIdems]

/-- `formInv` as a map over `primIdems`. -/
theorem formInv_eq_map {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K)
    (C : Subalgebra K (Matrix ι ι K)) :
    formInv B C = (primIdems C).val.map
      fun e => (idemFieldDim C e, idemMult e, idemTag B C e) := by
  classical
  unfold formInv primIdems
  congr

/-- Every nonzero idempotent of a commutative `C` lies above a primitive idempotent. -/
theorem exists_primIdem_le {C : Subalgebra K (Matrix ι ι K)} (hC : IsRedComm C)
    {t : Matrix ι ι K} (ht : t ∈ C) (htt : t * t = t) (ht0 : t ≠ 0) :
    ∃ u, IsPrimIdem C u ∧ u * t = u := by
  classical
  let S : Matrix ι ι K → Finset (Matrix ι ι K) := fun v =>
    (Finset.univ : Finset (Matrix ι ι K)).filter fun w => w ∈ C ∧ w * w = w ∧ w * v = w
  let T : Finset (Matrix ι ι K) :=
    (Finset.univ : Finset (Matrix ι ι K)).filter fun w => w ∈ C ∧ w * w = w ∧ w ≠ 0 ∧ w * t = w
  have hTne : T.Nonempty := ⟨t, by simp [T, ht, htt, ht0]⟩
  obtain ⟨u, huT, hmin⟩ := Finset.exists_min_image T (fun v => (S v).card) hTne
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at huT hmin
  obtain ⟨huC, huu, hu0, hut⟩ := huT
  refine ⟨u, ⟨huC, hu0, huu, fun f hf hff => ?_⟩, hut⟩
  by_cases hz : u * f = 0
  · exact Or.inl hz
  · right
    have hufC : u * f ∈ C := C.mul_mem huC hf
    have hufidem : (u * f) * (u * f) = u * f := by
      calc (u * f) * (u * f) = u * (f * u) * f := by simp only [mul_assoc]
        _ = u * (u * f) * f := by rw [hC.1 f hf u huC]
        _ = (u * u) * (f * f) := by simp only [mul_assoc]
        _ = u * f := by rw [huu, hff]
    have hle : (u * f) * t = u * f := by
      rw [mul_assoc, hC.1 f hf t ht, ← mul_assoc, hut]
    have hcard := hmin (u * f) ⟨hufC, hufidem, hz, hle⟩
    by_contra hne
    have hfu : u * f * u = u * f := by
      calc u * f * u = u * (f * u) := by rw [mul_assoc]
        _ = u * (u * f) := by rw [hC.1 f hf u huC]
        _ = (u * u) * f := by rw [mul_assoc]
        _ = u * f := by rw [huu]
    have hsub : S (u * f) ⊂ S u := by
      refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨u, ?_, ?_⟩
      · intro w hw
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        refine ⟨hw.1, hw.2.1, ?_⟩
        calc w * u = (w * (u * f)) * u := by rw [hw.2.2]
          _ = w * (u * f * u) := by rw [mul_assoc]
          _ = w * (u * f) := by rw [hfu]
          _ = w := hw.2.2
      · simp [S, huC, huu]
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro _ _ h
        have h' : u * (u * f) = u * f := by rw [← mul_assoc, huu]
        exact hne (h'.symm.trans h)
    exact absurd hcard (not_le.2 (Finset.card_lt_card hsub))

/-- Reduced commutative `C`: the primitive idempotents sum to `1`. -/
theorem sum_primIdems {C : Subalgebra K (Matrix ι ι K)} (hC : IsRedComm C) :
    ∑ e ∈ primIdems C, e = 1 := by
  classical
  set s := ∑ e ∈ primIdems C, e with hs
  have hsC : s ∈ C := Subalgebra.sum_mem _ fun e he => (mem_primIdems.1 he).1
  have hes : ∀ e ∈ primIdems C, e * s = e := by
    intro e he
    rw [hs, Finset.mul_sum, Finset.sum_eq_single e]
    · exact (mem_primIdems.1 he).2.2.1
    · intro f hf hfe
      exact IsPrimIdem.mul_eq_zero hC (mem_primIdems.1 he) (mem_primIdems.1 hf) (Ne.symm hfe)
    · intro h; exact absurd he h
  have hss : s * s = s := by
    conv_lhs => rw [hs, Finset.sum_mul]
    exact (Finset.sum_congr rfl hes).trans hs.symm
  by_contra hne
  set t := 1 - s with htdef
  have htC : t ∈ C := C.sub_mem C.one_mem hsC
  have htt : t * t = t := by
    simp only [htdef, sub_mul, mul_sub, one_mul, mul_one, hss]; abel
  have ht0 : t ≠ 0 := fun h => hne (sub_eq_zero.1 h).symm
  obtain ⟨u, hu, hut⟩ := exists_primIdem_le hC htC htt ht0
  have h1 := hes u (mem_primIdems.2 hu)
  have : u * t = 0 := by simp [htdef, mul_sub, h1]
  exact hu.2.1 (hut.symm.trans this)

variable {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
  {C : Subalgebra K (Matrix ι ι K)}

/-- The adjoint of a product is the reversed product of adjoints. -/
theorem IsAdj.mul {X X' Y Y' : Matrix ι ι K} (hX : IsAdj B X X') (hY : IsAdj B Y Y') :
    IsAdj B (X * Y) (Y' * X') := by
  intro u v
  rw [← Matrix.mulVec_mulVec, hX, hY, Matrix.mulVec_mulVec]

/-- The adjoint is unique. -/
theorem IsAdj.unique (hB : IsSymmForm B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {X Y Y' : Matrix ι ι K} (h : IsAdj B X Y) (h' : IsAdj B X Y') : Y = Y' := by
  apply matrix_eq_of_mulVec_eq
  intro v
  have := right_nondeg hnd σ.injective (w := Y *ᵥ v - Y' *ᵥ v)
    fun u => by rw [map_sub, ← h, ← h', sub_self]
  exact sub_eq_zero.1 this

/-- The adjoint of a primitive idempotent is a primitive idempotent. -/
theorem exists_adj_primIdem (hB : IsSymmForm B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    (hC : IsRedComm C) (s : IsStarStable B C) {e : Matrix ι ι K} (he : IsPrimIdem C e) :
    ∃ f, IsPrimIdem C f ∧ IsAdj B e f := by
  obtain ⟨ε, hε⟩ := id hB
  obtain ⟨f, hfC, hef'⟩ := s e he.1
  have hef : IsAdj B e f := hef'
  have hidem : ∀ {g g'}, g * g = g → IsAdj B g g' → g' * g' = g' := by
    intro g g' hg hgg'
    have := hgg'.mul hgg'
    rw [hg] at this
    exact (IsAdj.unique hB hnd this hgg')
  refine ⟨f, ⟨hfC, ?_, hidem he.2.2.1 hef, ?_⟩, hef⟩
  · rintro rfl
    apply he.2.1
    apply matrix_eq_of_mulVec_eq
    intro u
    rw [Matrix.zero_mulVec]
    refine hnd _ trivial fun w _ => ?_
    rw [hef, Matrix.zero_mulVec, map_zero]
  · intro g hg hgg
    obtain ⟨g', hg'C, hgg''⟩ := s g hg
    have hgg' : IsAdj B g g' := hgg''
    have hg'i := hidem hgg hgg'
    have hmul : IsAdj B (e * g') (g * f) := hef.mul (hgg'.symm hε)
    rcases he.2.2.2 g' hg'C hg'i with h | h
    · left
      rw [h] at hmul
      have h0 : IsAdj B (0 : Matrix ι ι K) 0 := fun u v => by simp
      rw [hC.1 f hfC g hg, IsAdj.unique hB hnd hmul h0]
    · right
      rw [h] at hmul
      rw [hC.1 f hfC g hg]
      exact IsAdj.unique hB hnd hmul hef

/-- Counting: if `Q` pairs injectively against `P`, then `dim Q ≤ dim P`. -/
theorem finrank_le_of_pairing (hB : IsSymmForm B) (P Q : Submodule K (ι → K))
    (h : ∀ v ∈ Q, (∀ u ∈ P, B u v = 0) → v = 0) :
    Module.finrank K Q ≤ Module.finrank K P := by
  let φ : Q → Module.Dual K P := fun v =>
    { toFun := fun u => B u.1 v.1
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  have hinj : Function.Injective φ := by
    intro v v' hvv
    have : (v.1 - v'.1) = 0 := h _ (Q.sub_mem v.2 v'.2) fun u hu => by
      have := LinearMap.congr_fun hvv ⟨u, hu⟩
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [map_sub, this, sub_self]
    exact Subtype.ext (sub_eq_zero.1 this)
  haveI : Finite (Module.Dual K P) := Module.finite_of_finite K
  have hc := Nat.card_le_card_of_injective φ hinj
  rw [Module.natCard_eq_pow_finrank (K := K) (V := Q),
    Module.natCard_eq_pow_finrank (K := K) (V := Module.Dual K P),
    Subspace.dual_finrank_eq] at hc
  have h1 : 1 < Nat.card K := Finite.one_lt_card
  exact (Nat.pow_le_pow_iff_right h1).1 hc

/-- General fact: for finite-dimensional `K`-spaces over a finite field, `|P| ≤ |Q|` implies
`dim P ≤ dim Q`. -/
theorem finrank_le_of_card_le {P Q : Type*} [AddCommGroup P] [Module K P] [Module.Finite K P]
    [AddCommGroup Q] [Module K Q] [Module.Finite K Q] (h : Nat.card P ≤ Nat.card Q) :
    Module.finrank K P ≤ Module.finrank K Q := by
  rw [Module.natCard_eq_pow_finrank (K := K) (V := P),
    Module.natCard_eq_pow_finrank (K := K) (V := Q)] at h
  exact (Nat.pow_le_pow_iff_right Finite.one_lt_card).1 h

/-- If `f` is the adjoint of an idempotent `e` and is idempotent, then the multiplicity of `f` is at most
that of `e`. -/
theorem idemMult_le_of_adj (hB : IsSymmForm B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {e f : Matrix ι ι K} (hef : IsAdj B e f) (hff : f * f = f) : idemMult f ≤ idemMult e := by
  unfold idemMult
  refine finrank_le_of_pairing hB _ _ fun v hv hv0 => ?_
  obtain ⟨w, rfl⟩ := hv
  simp only [Matrix.mulVecLin_apply] at hv0 ⊢
  refine right_nondeg hnd σ.injective fun u => ?_
  calc B u (f *ᵥ w) = B u (f *ᵥ (f *ᵥ w)) := by rw [Matrix.mulVec_mulVec, hff]
    _ = B (e *ᵥ u) (f *ᵥ w) := (hef u _).symm
    _ = 0 := hv0 _ ⟨u, rfl⟩

/-- The field dimension of a primitive idempotent is at most that of its adjoint (both in `C`). -/
theorem idemFieldDim_le_of_adj (hB : IsSymmForm B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    (hC : IsRedComm C) (s : IsStarStable B C) {e f : Matrix ι ι K}
    (hef : IsAdj B e f) (he : e ∈ C) (hf : f ∈ C) :
    idemFieldDim C e ≤ idemFieldDim C f := by
  obtain ⟨ε, hε⟩ := id hB
  unfold idemFieldDim
  refine finrank_le_of_card_le ?_
  have hex : ∀ x : Submodule.map (LinearMap.mulLeft K e) (Subalgebra.toSubmodule C),
      ∃ y : Submodule.map (LinearMap.mulLeft K f) (Subalgebra.toSubmodule C),
        IsAdj B (x : Matrix ι ι K) y := by
    rintro ⟨x, hx⟩
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨c', hc'C, hcc''⟩ := s c hc
    have hcc' : IsAdj B c c' := hcc''
    refine ⟨⟨f * c', Submodule.mem_map.2 ⟨c', hc'C, rfl⟩⟩, ?_⟩
    have := hef.mul hcc'
    rw [hC.1 c' hc'C f hf] at this
    exact this
  choose y hy using hex
  refine Nat.card_le_card_of_injective y fun x x' h => ?_
  apply Subtype.ext
  have h1 := hy x
  have h2 := hy x'
  rw [h] at h1
  exact IsAdj.unique hB hnd (h1.symm hε) (h2.symm hε)

/-- The invariants `(d, m)` are the same for a primitive idempotent and its adjoint. -/
theorem idemInv_adj (hB : IsSymmForm B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    (hC : IsRedComm C) (s : IsStarStable B C) {e f : Matrix ι ι K}
    (he : IsPrimIdem C e) (hf : IsPrimIdem C f) (hef : IsAdj B e f) :
    idemFieldDim C e = idemFieldDim C f ∧ idemMult e = idemMult f := by
  obtain ⟨ε, hε⟩ := id hB
  exact ⟨le_antisymm (idemFieldDim_le_of_adj hB hnd hC s hef he.1 hf.1)
      (idemFieldDim_le_of_adj hB hnd hC s (hef.symm hε) hf.1 he.1),
    le_antisymm (idemMult_le_of_adj hB hnd (hef.symm hε) he.2.2.1)
      (idemMult_le_of_adj hB hnd hef hf.2.2.1)⟩

/-- Tag `0` means exactly that the primitive idempotent is not self-adjoint. -/
theorem idemTag_eq_zero_iff (hB : IsSymmForm B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    (hC : IsRedComm C) (s : IsStarStable B C) {e f : Matrix ι ι K}
    (he : IsPrimIdem C e) (hf : IsPrimIdem C f) (hef : IsAdj B e f) :
    idemTag B C e = 0 ↔ f ≠ e := by
  classical
  have hiff : idemTag B C e = 0 ↔ ∀ u v, B (e *ᵥ u) (e *ᵥ v) = 0 := by
    unfold idemTag
    split_ifs with h1 h2 <;> simp [h1]
  rw [hiff]
  constructor
  · intro h hfe
    rw [hfe] at hef
    apply he.2.1
    apply matrix_eq_of_mulVec_eq
    intro u
    rw [Matrix.zero_mulVec]
    refine hnd _ trivial fun w _ => ?_
    have : B (e *ᵥ u) w = B (e *ᵥ (e *ᵥ u)) w := by
      rw [Matrix.mulVec_mulVec, he.2.2.1]
    rw [this, hef (e *ᵥ u) w]
    exact h u w
  · intro hne u v
    rw [hef, Matrix.mulVec_mulVec, IsPrimIdem.mul_eq_zero hC hf he hne, Matrix.zero_mulVec,
      map_zero]

end NikolovSegal.MS.Forms
