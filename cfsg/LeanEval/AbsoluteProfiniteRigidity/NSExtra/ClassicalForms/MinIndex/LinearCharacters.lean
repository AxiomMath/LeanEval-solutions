module

public import Mathlib

/-!
# Characters of `K`-vector spaces via the trace

For a finite field `K` of characteristic `p`, every additive character `(ι → K) →+ ZMod p`
is `x ↦ Tr_{K/𝔽_p}(c ⬝ᵥ x)` for a unique `c : ι → K`.
-/

@[expose] public section

namespace RandomGeneration

open Matrix

instance fact_ringChar_prime_of_finite (K : Type*) [Field K] [Finite K] :
    Fact (ringChar K).Prime :=
  ⟨CharP.char_is_prime K _⟩

noncomputable instance algebraZModRingChar (K : Type*) [Field K] :
    Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)

variable (K : Type*) [Field K] [Finite K]

/-- The additive map `x ↦ Tr_{K/𝔽_p}(c ⬝ᵥ x)`. -/
noncomputable def linTraceChar {ι : Type*} [Fintype ι] (c : ι → K) :
    (ι → K) →+ ZMod (ringChar K) where
  toFun x := Algebra.trace (ZMod (ringChar K)) K (c ⬝ᵥ x)
  map_zero' := by simp
  map_add' x y := by simp [dotProduct_add]

variable {K}

theorem linTraceChar_apply {ι : Type*} [Fintype ι] (c x : ι → K) :
    linTraceChar K c x = Algebra.trace (ZMod (ringChar K)) K (c ⬝ᵥ x) := rfl

/-- `c ↦ linTraceChar c` is injective. -/
theorem linTraceChar_injective {ι : Type*} [Fintype ι] :
    Function.Injective (linTraceChar K (ι := ι)) := by
  classical
  intro c c' h
  funext i
  by_contra hne
  have hne' : c i - c' i ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate K hne'
  have := congrArg (fun f => f (Pi.single i b)) h
  simp only [linTraceChar_apply, dotProduct_single, mul_comm b] at this
  apply hb
  rw [sub_mul, map_sub, this]; exact sub_self _

/-- Every additive character of `ι → K` is a `linTraceChar`. -/
theorem exists_linTraceChar_eq {ι : Type*} [Fintype ι] (f : (ι → K) →+ ZMod (ringChar K)) :
    ∃ c : ι → K, linTraceChar K c = f := by
  classical
  have hnd := traceForm_nondegenerate (ZMod (ringChar K)) K
  have key : ∀ i : ι, ∃ a : K, ∀ y : K, Algebra.trace (ZMod (ringChar K)) K (a * y) =
      f (Pi.single i y) := by
    intro i
    let g : K →ₗ[ZMod (ringChar K)] ZMod (ringChar K) :=
      { toFun := fun y => f (Pi.single i y)
        map_add' := fun a b => by simp [Pi.single_add]
        map_smul' := fun c y => by
          have h1 : c • y = c.val • y := by
            rw [← Nat.cast_smul_eq_nsmul (ZMod (ringChar K)), ZMod.natCast_zmod_val]
          have h2 := map_nsmul (AddMonoidHom.single (fun _ : ι => K) i) c.val y
          simp only [AddMonoidHom.single_apply] at h2
          show f (Pi.single i (c • y)) = c * f (Pi.single i y)
          rw [h1, h2, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val] }
    obtain ⟨a, ha⟩ := (Algebra.traceForm (ZMod (ringChar K)) K).toDual hnd |>.surjective g
    refine ⟨a, fun y => ?_⟩
    have := LinearMap.congr_fun ha y
    rw [LinearMap.BilinForm.toDual_def] at this
    simpa [g, Algebra.traceForm_apply] using this
  choose c hc using key
  refine ⟨c, ?_⟩
  refine AddMonoidHom.ext fun x => ?_
  have hx : x = ∑ i, Pi.single i (x i) := (Finset.univ_sum_single x).symm
  conv_rhs => rw [hx]
  rw [map_sum]
  simp only [linTraceChar_apply, dotProduct, ← hc, ← map_sum]

section Orbit

/-- Any two nonzero vectors of a finite-dimensional space are related by a linear automorphism. -/
theorem exists_linearEquiv_apply_eq_of_ne_zero {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : E ≃ₗ[F] E, g x = y := by
  let f := (LinearEquiv.toSpanNonzeroSingleton F E x hx).symm.trans
    (LinearEquiv.toSpanNonzeroSingleton F E y hy)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, ?_⟩
  have h1 : (LinearEquiv.toSpanNonzeroSingleton F E x hx).symm
      ⟨x, Submodule.mem_span_singleton_self x⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.toSpanNonzeroSingleton_apply]
    simp
  have h2 := hg ⟨x, Submodule.mem_span_singleton_self x⟩
  rw [← h2]
  simp only [f, LinearEquiv.trans_apply, h1, LinearEquiv.toSpanNonzeroSingleton_apply, one_smul]

variable {G : Type*} [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Conjugates of a character.** Let `φ : (ι → K) → G` be an injective homomorphism with image
`Z`, and suppose that for each `T` in a set `M` of matrices some element `g` of the normaliser
of `Z` acts on `Z` by `φ x ↦ φ (T x)`. Then for each nontrivial character `χ` of `Z` there is
`c₀ ≠ 0` such that the number of the `c₀ ᵥ* T` (`T ∈ M`) is at most the number of conjugates of `χ`
under the normaliser. -/
theorem ncard_orbit_le_ncard_conjugates (φ : Multiplicative (ι → K) →* G)
    (hφ : Function.Injective φ) (M : Set (Matrix ι ι K))
    (hM : ∀ T ∈ M, IsUnit T ∧ ∃ g : G,
      ∀ x : ι → K, g * φ (Multiplicative.ofAdd x) * g⁻¹ = φ (Multiplicative.ofAdd (T *ᵥ x)))
    (χ : φ.range →* Multiplicative (ZMod (ringChar K))) (hχ : χ ≠ 1) :
    ∃ c₀ : ι → K, c₀ ≠ 0 ∧ {c | ∃ T ∈ M, c = c₀ ᵥ* T}.ncard ≤
      {ψ : φ.range →* Multiplicative (ZMod (ringChar K)) |
        ∃ g ∈ Subgroup.normalizer (φ.range : Set G), ∀ (z : φ.range)
          (h : g * (z : G) * g⁻¹ ∈ φ.range), ψ z = χ ⟨_, h⟩}.ncard := by
  classical
  let η : Multiplicative (ι → K) ≃* φ.range := MonoidHom.ofInjective hφ
  have hη : ∀ u, (η u : G) = φ u := fun u => rfl
  let f : (ι → K) →+ ZMod (ringChar K) :=
    AddMonoidHom.mk' (fun x => Multiplicative.toAdd (χ (η (Multiplicative.ofAdd x))))
      (fun a b => by simp [map_mul])
  have hf : ∀ x, χ (η (Multiplicative.ofAdd x)) = Multiplicative.ofAdd (f x) := fun x => rfl
  have hf0 : f ≠ 0 := by
    intro h0
    apply hχ
    ext z
    obtain ⟨u, rfl⟩ := η.surjective z
    have := hf (Multiplicative.toAdd u)
    rw [h0] at this
    simpa using this
  obtain ⟨c₀, hc₀⟩ := exists_linTraceChar_eq f
  have hc0ne : c₀ ≠ 0 := by
    rintro rfl
    apply hf0
    rw [← hc₀]
    refine AddMonoidHom.ext fun x => ?_
    simp [linTraceChar_apply]
  let ψ : (ι → K) → (φ.range →* Multiplicative (ZMod (ringChar K))) := fun c =>
    (AddMonoidHom.toMultiplicative (linTraceChar K c)).comp η.symm.toMonoidHom
  have hψ : ∀ c x, ψ c (η (Multiplicative.ofAdd x)) = Multiplicative.ofAdd (linTraceChar K c x) := by
    intro c x
    simp [ψ]
  refine ⟨c₀, hc0ne, ?_⟩
  have hfin : Set.Finite {ψ : φ.range →* Multiplicative (ZMod (ringChar K)) |
        ∃ g ∈ Subgroup.normalizer (φ.range : Set G), ∀ (z : φ.range)
          (h : g * (z : G) * g⁻¹ ∈ φ.range), ψ z = χ ⟨_, h⟩} := by
    haveI : Finite φ.range := Finite.of_equiv _ η.toEquiv
    haveI : Finite (φ.range →* Multiplicative (ZMod (ringChar K))) :=
      Finite.of_injective (fun χ : φ.range →* Multiplicative (ZMod (ringChar K)) =>
        (χ : φ.range → Multiplicative (ZMod (ringChar K)))) DFunLike.coe_injective
    exact Set.toFinite _
  refine Set.ncard_le_ncard_of_injOn ψ ?_ ?_ hfin
  · rintro c ⟨T, hT, rfl⟩
    obtain ⟨hTu, g, hgact⟩ := hM T hT
    have hg : g ∈ Subgroup.normalizer (φ.range : Set G) := by
      rw [Subgroup.mem_normalizer_iff]
      intro h
      constructor
      · rintro ⟨u, rfl⟩
        obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective u
        exact ⟨_, (hgact x).symm⟩
      · rintro ⟨y, hy⟩
        obtain ⟨y', rfl⟩ := Multiplicative.ofAdd.surjective y
        have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).1 hTu
        have h1 : T *ᵥ (T⁻¹ *ᵥ y') = y' := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
        have h2 := hgact (T⁻¹ *ᵥ y')
        rw [h1, hy] at h2
        have h3 : h = φ (Multiplicative.ofAdd (T⁻¹ *ᵥ y')) := by
          exact (mul_left_cancel (mul_right_cancel h2)).symm
        exact ⟨_, h3.symm⟩
    refine ⟨g, hg, fun z h => ?_⟩
    obtain ⟨u, rfl⟩ := η.surjective z
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective u
    have e : (⟨g * ((η (Multiplicative.ofAdd x) : φ.range) : G) * g⁻¹, h⟩ : φ.range) =
        η (Multiplicative.ofAdd (T *ᵥ x)) := by
      apply Subtype.ext
      exact hgact x
    rw [e, hψ, hf]
    congr 1
    rw [← hc₀]
    simp only [linTraceChar_apply, dotProduct_mulVec]
  · intro c _ c' _ h
    apply linTraceChar_injective (ι := ι) (K := K)
    refine AddMonoidHom.ext fun x => ?_
    have := congrArg (fun χ => χ (η (Multiplicative.ofAdd x))) h
    simp only [hψ] at this
    exact Multiplicative.ofAdd.injective this

/-- If the matrices in `M` include all the invertible ones, the nonzero vectors are all reachable. -/
theorem ncard_orbit_ge_of_units [Nonempty ι] (c₀ : ι → K) (hc₀ : c₀ ≠ 0) :
    Nat.card (ι → K) - 1 ≤ {c | ∃ T ∈ {T : Matrix ι ι K | IsUnit T}, c = c₀ ᵥ* T}.ncard := by
  classical
  have hsub : {c : ι → K | c ≠ 0} ⊆ {c | ∃ T ∈ {T : Matrix ι ι K | IsUnit T}, c = c₀ ᵥ* T} := by
    intro c hc
    obtain ⟨g, hg⟩ := exists_linearEquiv_apply_eq_of_ne_zero (F := K) hc₀ hc
    refine ⟨(LinearMap.toMatrix' g.toLinearMap)ᵀ, ?_, ?_⟩
    · rw [Set.mem_setOf_eq, Matrix.isUnit_transpose]
      have : IsUnit g.toLinearMap := Module.End.isUnit_iff _ |>.2 g.bijective
      exact this.map (LinearMap.toMatrixAlgEquiv' (R := K) (n := ι))
    · rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose, LinearMap.toMatrix'_mulVec]
      exact hg.symm
  have h1 : ({c : ι → K | c ≠ 0}).ncard = Nat.card (ι → K) - 1 := by
    have : {c : ι → K | c ≠ 0} = (Set.univ : Set (ι → K)) \ {0} := by
      ext c; simp
    rw [this, Set.ncard_diff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ]
  rw [← h1]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

end Orbit

end RandomGeneration
