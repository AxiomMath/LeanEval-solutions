module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S3Proofs.GenEtale
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S3Proofs.LocQuot

set_option maxSynthPendingDepth 3

/-!
# S3: `Split.exists_maximal_split` without the étaleness hypothesis
-/

@[expose] public noncomputable section

universe u

namespace KLOS.S893.S3

open KLOS


/-- The contraction of a maximal ideal of a finite-type `k`-algebra `A'` to any `k`-algebra `A`
is maximal (Nullstellensatz). -/
theorem maximal_comap_of_finiteType {k A A' : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing A'] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A'] [Algebra.FiniteType k A']
    (m' : Ideal A') [m'.IsMaximal] : (m'.comap (algebraMap A A')).IsMaximal := by
  letI : Field (A' ⧸ m') := Ideal.Quotient.field m'
  haveI : Algebra.FiniteType k (A' ⧸ m') := inferInstance
  haveI : Module.Finite k (A' ⧸ m') := finite_of_finite_type_of_isJacobsonRing k _
  haveI : Algebra.IsIntegral k (A' ⧸ m') := inferInstance
  set m := m'.comap (algebraMap A A') with hm
  let f : A ⧸ m →ₐ[k] A' ⧸ m' := Ideal.quotientMapₐ m' (IsScalarTower.toAlgHom k A A') le_rfl
  have hf : Function.Injective f := Ideal.quotientMap_injective
  haveI : m.IsPrime := Ideal.comap_isPrime _ _
  haveI : Algebra.IsIntegral k (A ⧸ m) := Algebra.IsIntegral.of_injective f hf
  have : IsField (A ⧸ m) := isField_of_isIntegral_of_isField' (Field.toIsField k)
  exact Ideal.Quotient.maximal_of_isField _ this


/-- Descent of a splitting from the localisation at `g ∉ m`. -/
theorem isSplitAlg_of_away {A B A' B' : Type u} [CommRing A] [CommRing B] [CommRing A']
    [CommRing B'] [Algebra A B] [Algebra A A'] [Algebra A' B'] [Algebra A B'] [Algebra B B']
    [IsScalarTower A A' B'] [IsScalarTower A B B'] (g : A) [IsLocalization.Away g A']
    [IsLocalization.Away (algebraMap A B g) B'] (m : Ideal A) [m.IsMaximal] (hg : g ∉ m)
    (m' : Ideal A') (hm : m.map (algebraMap A A') = m') (n : ℕ)
    (hn : IsSplitAlg (algebraMap A' B') m' n) : IsSplitAlg (algebraMap A B) m n := by
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  obtain ⟨t, ht⟩ : ∃ t : A, g * t - 1 ∈ m := by
    have hne : Ideal.Quotient.mk m g ≠ 0 := fun h => hg (Ideal.Quotient.eq_zero_iff_mem.1 h)
    obtain ⟨u, hu⟩ := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk m g)⁻¹)
    refine ⟨u, Ideal.Quotient.eq.1 ?_⟩
    rw [map_mul, hu, mul_inv_cancel₀ hne, map_one]
  have hA := bijective_quotientMap_away g m A' t ht
  have hB := bijective_quotientMap_away (algebraMap A B g) (m.map (algebraMap A B)) B' (algebraMap A B t)
    (by
      have : algebraMap A B g * algebraMap A B t - 1 = algebraMap A B (g * t - 1) := by simp
      rw [this]; exact Ideal.mem_map_of_mem _ ht)
  have hIeq : (m.map (algebraMap A B)).map (algebraMap B B') = m'.map (algebraMap A' B') := by
    rw [Ideal.map_map, ← hm, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
  let e1 : (B ⧸ m.map (algebraMap A B)) ≃ₐ[A] (B' ⧸ m'.map (algebraMap A' B')) :=
    (AlgEquiv.ofBijective (Ideal.quotientMapₐ ((m.map (algebraMap A B)).map (algebraMap B B'))
      (IsScalarTower.toAlgHom A B B') Ideal.le_comap_map) hB).trans
      (Ideal.quotientEquivAlgOfEq A hIeq)
  let e2 : (A ⧸ m) ≃ₐ[A] (A' ⧸ m') :=
    (AlgEquiv.ofBijective (Ideal.quotientMapₐ (m.map (algebraMap A A')) (Algebra.ofId A A')
      Ideal.le_comap_map) hA).trans (Ideal.quotientEquivAlgOfEq A hm)
  have h0 : (algebraMap A' B').toAlgebra = ‹Algebra A' B'› := Algebra.algebra_ext _ _ (fun r => rfl)
  have h1 : (algebraMap A B).toAlgebra = ‹Algebra A B› := Algebra.algebra_ext _ _ (fun r => rfl)
  have hn' := hn
  unfold IsSplitAlg at hn' ⊢
  rw [h0] at hn'
  rw [h1]
  obtain ⟨e3⟩ := hn'
  exact ⟨e1.trans ((e3.restrictScalars A).trans (AlgEquiv.piCongrRight fun _ => e2.symm))⟩

theorem exists_maximal_split_gen {k A B : Type u} [Field k] [CharZero k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] [FaithfulSMul A B]
    (hA : ¬ Algebra.IsAlgebraic k A) (f : A) (hf : f ≠ 0) :
    ∃ m : Ideal A, m.IsMaximal ∧ f ∉ m ∧ ∃ n, IsSplitAlg (algebraMap A B) m n := by
  classical
  haveI : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Algebra.IsIntegral A B := inferInstance
  haveI : Algebra.FinitePresentation A B :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI : Module.IsTorsionFree A B := inferInstance
  obtain ⟨g, hg0, hg⟩ := exists_away_formallyEtale (R := A) (S := B)
  let M := Submonoid.powers g
  let A' := Localization M
  let B' := Localization (Algebra.algebraMapSubmonoid B M)
  letI : Algebra A' B' := localizationAlgebra M B
  haveI : IsScalarTower A A' B' := isScalarTower_localizationAlgebra M B
  haveI : IsScalarTower A B B' := inferInstance
  have hBM : Algebra.algebraMapSubmonoid B M = Submonoid.powers (algebraMap A B g) := by
    simp [Algebra.algebraMapSubmonoid, M, Submonoid.map_powers]
  haveI : IsLocalization.Away (algebraMap A B g) B' := by
    unfold IsLocalization.Away; rw [← hBM]; infer_instance
  haveI : Algebra.FormallyEtale A B' := by
    let e : Localization.Away (algebraMap A B g) ≃ₐ[A] B' :=
      (IsLocalization.algEquiv (Submonoid.powers (algebraMap A B g))
        (Localization.Away (algebraMap A B g)) B').restrictScalars A
    exact Algebra.FormallyEtale.of_equiv e
  haveI : Algebra.FormallyEtale A' B' := Algebra.FormallyEtale.localization_base M
  haveI : Module.Finite A' B' := Module.Finite.of_isLocalization A B M
  haveI : IsNoetherianRing A' := inferInstance
  haveI : Algebra.FinitePresentation A' B' :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI : Algebra.Etale A' B' := ⟨inferInstance, inferInstance⟩
  haveI : IsDomain A' :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hg0)
  haveI : IsDomain B' := IsLocalization.isDomain_of_le_nonZeroDivisors B'
    (M := Algebra.algebraMapSubmonoid B M)
    (map_le_nonZeroDivisors_of_injective (algebraMap A B) (FaithfulSMul.algebraMap_injective A B)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hg0))
  haveI : FaithfulSMul A' B' := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact IsLocalization.map_injective_of_injective M A' B' (FaithfulSMul.algebraMap_injective A B)
  have hinjA : Function.Injective (algebraMap A A') :=
    IsLocalization.injective A' (powers_le_nonZeroDivisors_of_noZeroDivisors hg0)
  haveI : Algebra.FiniteType k A' := inferInstance
  have hA' : ¬ Algebra.IsAlgebraic k A' := by
    intro h
    apply hA
    exact Algebra.IsAlgebraic.of_injective (IsScalarTower.toAlgHom k A A') hinjA
  obtain ⟨m', hm', hfm', hn⟩ := Split.exists_maximal_split (k := k) (A := A') (B := B') hA'
    (algebraMap A A' f) (by simpa using (map_ne_zero_iff _ hinjA).2 hf)
  haveI : IsScalarTower k A A' := inferInstance
  haveI := maximal_comap_of_finiteType (k := k) (A := A) m'
  set m := m'.comap (algebraMap A A') with hmdef
  have hmm : m.map (algebraMap A A') = m' := IsLocalization.map_comap M A' m'
  have hgm : g ∉ m := by
    intro h
    have : algebraMap A A' g ∈ m' := h
    exact hm'.ne_top (Ideal.eq_top_of_isUnit_mem _ this
      (IsLocalization.map_units A' (⟨g, Submonoid.mem_powers g⟩ : M)))
  refine ⟨m, inferInstance, ?_, Module.finrank A' B', ?_⟩
  · exact hfm'
  · exact isSplitAlg_of_away g m hgm m' hmm _ hn



end KLOS.S893.S3

end
