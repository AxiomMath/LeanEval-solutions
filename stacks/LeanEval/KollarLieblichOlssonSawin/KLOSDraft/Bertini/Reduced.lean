module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Definable
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedSpread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedPieces

set_option maxSynthPendingDepth 3

/-!
# Bertini for geometric reducedness (KLOS EF-13)

Let `k` be an infinite field and `Z` a geometrically reduced scheme of finite type over `k`, with
an invertible module `L` and generating global sections `s₀, …, s_N`, such that the associated
morphism `ν = φ_{(L,s)} : Z ⟶ ℙᴺ_k` ([Stacks, Tag 01NE]) is an immersion.  The hyperplane section
`ν⁻¹(V(ℓ))` for `ℓ ∈ kᴺ⁺¹` is the zero scheme of the section `∑ ℓᵢ sᵢ` of `L`.

`KLOS.bertini_geometricallyReduced`: for `ℓ` in a nonempty Zariski open set of `kᴺ⁺¹` the hyperplane
section is geometrically reduced over `k`, and no irreducible component of `Z` is contained in it.

Proof architecture (see the module docstrings): `ReducedCore` (algebra: generic hyperplane section
is reduced), `ReducedSpread` (constructibility ⟹ a nonzero polynomial `b` such that the hyperplane
sections `ℓ`, `b(ℓ) ≠ 0`, are geometrically reduced), `ReducedScheme` (scheme ⟹ affine algebra
data), and the assembly below.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {k : Type u} [Field k] {N : ℕ} {Z : Scheme.{u}} {L : Z.Modules}

/-- `{ℓ | P(ℓ) ≠ 0}` is Zariski open. -/
theorem isZariskiOpen_eval_ne_zero (P : MvPolynomial (Fin (N + 1)) k) :
    IsZariskiOpen (k := k) {ℓ : Fin (N + 1) → k | MvPolynomial.eval ℓ P ≠ 0} := by
  refine ⟨N + 1, Pi.basisFun k (Fin (N + 1)), {P}, ?_⟩
  ext ℓ
  simp [Pi.basisFun_repr]

/-- A proper ideal `ζ` of a `k`-algebra `R` and a family `g` with `g j` a unit: the set of `ℓ` with
`∑ ℓᵢ gᵢ ∈ ζ` is contained in the zero set of a nonzero linear polynomial. -/
theorem exists_poly_hyperplaneElement_notMem {ι : Type} [Fintype ι] [DecidableEq ι]
    {R : Type u} [CommRing R] [Algebra k R] (g : ι → R) (j : ι) (hj : IsUnit (g j)) (ζ : Ideal R)
    (hζ : ζ ≠ ⊤) :
    ∃ c : MvPolynomial ι k, c ≠ 0 ∧ ∀ ℓ : ι → k, MvPolynomial.eval ℓ c ≠ 0 →
      hyperplaneElement k g ℓ ∉ ζ := by
  let Φ : (ι → k) →ₗ[k] R ⧸ ζ :=
    (Submodule.mkQ (ζ.restrictScalars k)).comp (Fintype.linearCombination k g)
  have hΦ : ∀ ℓ, Φ ℓ = Ideal.Quotient.mk ζ (hyperplaneElement k g ℓ) := fun ℓ => by
    have h : Fintype.linearCombination k g ℓ = hyperplaneElement k g ℓ := by
      simp [hyperplaneElement, Fintype.linearCombination_apply, Algebra.smul_def]
    show Submodule.Quotient.mk (Fintype.linearCombination k g ℓ) = _
    rw [h]; rfl
  have hlt : LinearMap.ker Φ < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => ?_
    have h1 : (Pi.single j (1 : k) : ι → k) ∈ LinearMap.ker Φ := by rw [h]; trivial
    rw [LinearMap.mem_ker, hΦ, Ideal.Quotient.eq_zero_iff_mem] at h1
    have : hyperplaneElement k g (Pi.single j 1) = g j := by
      simp [hyperplaneElement, Pi.single_apply, apply_ite]
    rw [this] at h1
    exact hζ (Ideal.eq_top_of_isUnit_mem ζ h1 hj)
  obtain ⟨φ0, hφ0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  let c : MvPolynomial ι k := ∑ i, MvPolynomial.C (φ0 (Pi.single i 1)) * MvPolynomial.X i
  have hc : ∀ ℓ : ι → k, MvPolynomial.eval ℓ c = φ0 ℓ := fun ℓ => by
    rw [LinearMap.pi_apply_eq_sum_univ φ0 ℓ]
    simp only [c, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 2
    ext m
    simp [Pi.single_apply, eq_comm]
  refine ⟨c, ?_, fun ℓ hℓ hmem => ?_⟩
  · intro h0
    apply hφ0
    refine LinearMap.ext fun ℓ => ?_
    have := hc ℓ
    rw [h0] at this
    simpa using this.symm
  · have : ℓ ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker, hΦ, Ideal.Quotient.eq_zero_iff_mem]; exact hmem
    exact hℓ (by rw [hc]; exact hker this)

/-- **Bertini's theorem for geometric reducedness** (KLOS EF-13; Jouanolou, *Théorèmes de Bertini
et applications*, Thm. 6.3(3); Flenner–O'Carroll–Vogel, *Joins and intersections*, 3.4). -/
theorem bertini_geometricallyReduced [Infinite k] (f : Z ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [GeometricallyReduced f]
    [SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property L]
    [Stacks.Ample.IsInvertibleModule Z L] (s : Fin (N + 1) → Γ(L, ⊤))
    (hs : Stacks.ProjectiveFromSections.GeneratesStalks s)
    [IsImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f)] :
    ∃ U : Set (Fin (N + 1) → k), IsZariskiOpen (k := k) U ∧ U.Nonempty ∧
      ∀ ℓ ∈ U, ℓ ≠ 0 ∧
        GeometricallyReduced ((zeroScheme Z L (hyperplaneSection f s ℓ)).subschemeι ≫ f) ∧
        ∀ η : Z, closure {η} ∈ irreducibleComponents Z →
          η ∉ (zeroScheme Z L (hyperplaneSection f s ℓ)).support := by
  classical
  obtain ⟨𝒜, h𝒜, V, j, hV, hVa, hcov⟩ := exists_piece_cover f s hs
  haveI := h𝒜
  haveI : Fintype 𝒜 := Fintype.ofFinite 𝒜
  haveI : ∀ a, Algebra.FiniteType k (PieceRing f (V a)) := fun a => piece_finiteType f (V a) (hVa a)
  haveI : ∀ a, Algebra.IsGeometricallyReduced k (PieceRing f (V a)) :=
    fun a => piece_geometricallyReduced f (V a) (hVa a)
  have hu := fun a => piece_chartUnramified f s hs (j a) (V a) (hV a) (hVa a)
  have hj1 : ∀ a, IsUnit (pieceRatio f s (j a) (hV a) (j a)) := fun a => by
    rw [pieceRatio_self]; exact isUnit_one
  choose b hb0 hb using fun a =>
    exists_nonzero_poly_isGeometricallyReduced_quotient (pieceRatio f s (j a) (hV a)) (j a)
      (hj1 a) (hu a)
  -- finitely many minimal primes in each piece
  have hfin : ∀ a, (minimalPrimes (PieceRing f (V a))).Finite := fun a => by
    haveI : IsNoetherianRing (PieceRing f (V a)) := Algebra.FiniteType.isNoetherianRing k _
    exact Ideal.finite_minimalPrimes_of_isNoetherianRing _ ⊥
  have hc : ∀ (a : 𝒜) (ζ : Ideal (PieceRing f (V a))), ∃ c : MvPolynomial (Fin (N + 1)) k,
      c ≠ 0 ∧ ∀ ℓ : Fin (N + 1) → k, MvPolynomial.eval ℓ c ≠ 0 →
        ζ ∈ minimalPrimes (PieceRing f (V a)) →
          hyperplaneElement k (pieceRatio f s (j a) (hV a)) ℓ ∉ ζ := by
    intro a ζ
    by_cases hζ : ζ ∈ minimalPrimes (PieceRing f (V a))
    · obtain ⟨c, hc0, hc⟩ := exists_poly_hyperplaneElement_notMem (k := k)
        (pieceRatio f s (j a) (hV a)) (j a) (hj1 a) ζ hζ.1.1.ne_top
      exact ⟨c, hc0, fun ℓ hℓ _ => hc ℓ hℓ⟩
    · exact ⟨1, one_ne_zero, fun ℓ _ h => absurd h hζ⟩
  choose c hc0 hc using hc
  let P : MvPolynomial (Fin (N + 1)) k :=
    MvPolynomial.X 0 * (∏ a, b a) * ∏ a, ∏ ζ ∈ (hfin a).toFinset, c a ζ
  have hP0 : P ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun a _ => hb0 a
    · exact Finset.prod_ne_zero_iff.mpr fun a _ =>
        Finset.prod_ne_zero_iff.mpr fun ζ _ => hc0 a ζ
  refine ⟨{ℓ | MvPolynomial.eval ℓ P ≠ 0}, isZariskiOpen_eval_ne_zero P, ?_, ?_⟩
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    refine hP0 (MvPolynomial.funext fun ℓ => ?_)
    have : ℓ ∉ {ℓ : Fin (N + 1) → k | MvPolynomial.eval ℓ P ≠ 0} := by simp [hne]
    simpa using this
  · intro ℓ hℓ
    have hℓ' : MvPolynomial.eval ℓ P ≠ 0 := hℓ
    simp only [P, map_mul, map_prod, ne_eq, mul_eq_zero, Finset.prod_eq_zero_iff, not_or,
      not_exists, not_and, MvPolynomial.eval_X] at hℓ'
    obtain ⟨⟨hℓ0, hℓb⟩, hℓc⟩ := hℓ'
    refine ⟨fun h => hℓ0 (by simp [h]), ?_, ?_⟩
    · refine geometricallyReduced_zeroScheme_of_pieces f s V j hV hVa hcov ℓ fun a => ?_
      exact hb a ℓ (hℓb a (Finset.mem_univ a))
    · intro η hη
      have hηV : η ∈ ⨆ a, V a := by rw [hcov]; trivial
      obtain ⟨a, haη⟩ := TopologicalSpace.Opens.mem_iSup.mp hηV
      obtain ⟨ζ, hζ, hζ'⟩ := exists_minimalPrime_of_generic f s (j a) (V a) (hV a) (hVa a) η haη hη
      refine hζ' ℓ ?_
      exact hc a ζ ℓ (hℓc a (Finset.mem_univ a) ζ ((hfin a).mem_toFinset.mpr hζ)) hζ

end KLOS

end
