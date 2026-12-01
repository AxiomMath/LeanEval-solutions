module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.DepthGenDefs
public import StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness.Noetherian

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Leaf L3: dimension inequality

`D ⊆ T` with `D` a polynomial ring over a field `k`, `T` finite type over `k`, `ζ` a prime of `T`
with `ζ ∩ D = 0`, `ζ ⊆ Q` prime.  Then, on a nonempty open of `D` (NOT for all `Q`: blow-up chart `y ↦ x t` is a counterexample), `dim D_{Q∩D} ≤ dim (T/ζ)_Q`. Proof: generic freeness of `T/ζ` over `D` + going-down for flat maps.

Idea: `A = T/ζ` is an affine domain containing `D`; `dim A_Q = dim A - dim A/Q`,
`dim D_𝔭 = n - dim D/𝔭`, `dim A ≥ n`, and `dim A/Q ≤ dim D/𝔭 + (dim A - n)` by the transcendence
degree inequality `trdeg_{κ(𝔭)} κ(Q) ≤ trdeg_{Frac D} Frac A` (Stacks 00OK / dimension formula 02JX;
look in `StacksDraft` first: `DimensionFormula`, `RelativeDimension`).
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.SmoothCI.S2

universe u v w

theorem exists_ringKrullDim_loc_le_locQuot_aux {k : Type u} {ι : Type v} {T : Type w} [Field k] [Finite ι] [CommRing T]
    [Algebra (MvPolynomial ι k) T] [Algebra k T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FiniteType k T] (ζ : Ideal T) [ζ.IsPrime]
    (hD : ζ.comap (algebraMap (MvPolynomial ι k) T) = ⊥) :
    ∃ g : MvPolynomial ι k, g ≠ 0 ∧ ∀ (Q : Ideal T) [Q.IsPrime] (hζ : ζ ≤ Q),
      algebraMap (MvPolynomial ι k) T g ∉ Q →
      ringKrullDim (Localization.AtPrime (Q.under (MvPolynomial ι k))) ≤ ringKrullDim (locQuot ζ Q hζ) := by
  classical
  set D := MvPolynomial ι k with hDdef
  letI : Algebra D (T ⧸ ζ) := Ideal.Quotient.algebra D
  haveI : IsScalarTower D T (T ⧸ ζ) := inferInstance
  haveI : IsScalarTower k D (T ⧸ ζ) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k T (T ⧸ ζ), IsScalarTower.algebraMap_apply k D T,
        IsScalarTower.algebraMap_apply D T (T ⧸ ζ)]
  haveI : IsDomain (T ⧸ ζ) := Ideal.Quotient.isDomain ζ
  haveI : Algebra.FiniteType k (T ⧸ ζ) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k ζ) Ideal.Quotient.mk_surjective
  haveI : Algebra.FiniteType D (T ⧸ ζ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k D (T ⧸ ζ)
  obtain ⟨f, hf0, hfree⟩ := Module.exists_ne_zero_free_localizedModule_away.{max u v, w, w, max u v, w} (R := D) (S := T ⧸ ζ)
    (M := T ⧸ ζ)
  refine ⟨f, hf0, fun Q _ hζ hfQ => ?_⟩
  set A := T ⧸ ζ with hA
  set Q' : Ideal A := Q.map (Ideal.Quotient.mk ζ) with hQ'
  haveI hQ'p : Q'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hζ
  have hcomap : Ideal.comap (Ideal.Quotient.mk ζ) Q' = Q := Ideal.comap_map_mk hζ
  have hfQ' : algebraMap D A f ∉ Q' := by
    intro h
    apply hfQ
    rw [← hcomap]
    exact h
  -- the localizations
  let S : Submonoid D := Submonoid.powers f
  let Mf := Localization (Algebra.algebraMapSubmonoid A S)
  haveI hMfloc : IsLocalization (Algebra.algebraMapSubmonoid A S) Mf := inferInstance
  haveI hlm : IsLocalizedModule S (IsScalarTower.toAlgHom D A Mf).toLinearMap :=
    isLocalizedModule_iff_isLocalization.mpr hMfloc
  have hfreeMf : Module.Free (Localization.Away f) Mf :=
    hfree (Localization.Away f) Mf (IsScalarTower.toAlgHom D A Mf).toLinearMap
  haveI : Module.Flat (Localization.Away f) Mf := Module.Flat.of_free
  haveI : Module.Flat D (Localization.Away f) := IsLocalization.flat (Localization.Away f) S
  haveI : Module.Flat D Mf := Module.Flat.trans D (Localization.Away f) Mf
  -- the local ring at `Q'`
  have hle : Algebra.algebraMapSubmonoid A S ≤ Q'.primeCompl := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, rfl⟩ := hx
    intro hmem
    exact hfQ' (Ideal.IsPrime.mem_of_pow_mem hQ'p n (by simpa using hmem))
  letI : Algebra Mf (Localization.AtPrime Q') :=
    IsLocalization.localizationAlgebraOfSubmonoidLe Mf (Localization.AtPrime Q')
      (Algebra.algebraMapSubmonoid A S) Q'.primeCompl hle
  haveI : IsScalarTower A Mf (Localization.AtPrime Q') :=
    IsLocalization.localization_isScalarTower_of_submonoid_le Mf (Localization.AtPrime Q')
      (Algebra.algebraMapSubmonoid A S) Q'.primeCompl hle
  haveI : IsLocalization (Submonoid.map (algebraMap A Mf) Q'.primeCompl)
      (Localization.AtPrime Q') :=
    IsLocalization.isLocalization_of_submonoid_le Mf (Localization.AtPrime Q')
      (Algebra.algebraMapSubmonoid A S) Q'.primeCompl hle
  haveI : IsScalarTower D Mf (Localization.AtPrime Q') :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply D A Mf, IsScalarTower.algebraMap_apply D A (Localization.AtPrime Q'),
        IsScalarTower.algebraMap_apply A Mf (Localization.AtPrime Q')]
  haveI : Module.Flat Mf (Localization.AtPrime Q') :=
    IsLocalization.flat _ (Submonoid.map (algebraMap A Mf) Q'.primeCompl)
  haveI : Module.Flat D (Localization.AtPrime Q') := Module.Flat.trans D Mf _
  haveI : Algebra.HasGoingDown D (Localization.AtPrime Q') := Algebra.HasGoingDown.of_flat
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : IsNoetherianRing (Localization.AtPrime Q') := inferInstance
  haveI : IsNoetherianRing D := inferInstance
  set P : Ideal (Localization.AtPrime Q') := IsLocalRing.maximalIdeal _ with hP
  have hPunder : P.under D = Q.under D := by
    have h1 : Ideal.comap (algebraMap A (Localization.AtPrime Q')) P = Q' :=
      IsLocalization.AtPrime.comap_maximalIdeal (Localization.AtPrime Q') Q'
    rw [Ideal.under, Ideal.under, IsScalarTower.algebraMap_eq D A (Localization.AtPrime Q'),
      ← Ideal.comap_comap, h1, IsScalarTower.algebraMap_eq D T A, ← Ideal.comap_comap]
    rw [hQ']
    congr 1
  haveI : P.LiesOver (Q.under D) := ⟨hPunder.symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (Q.under D) P
  have h' : (Q.under D).height ≤ P.height := by rw [h]; exact le_self_add
  have e2 : ringKrullDim (locQuot ζ Q hζ) = (P.height : WithBot ℕ∞) :=
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim.symm
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (Q.under D) (Localization.AtPrime (Q.under D)),
    e2]
  exact_mod_cast h'


theorem exists_ringKrullDim_loc_le_locQuot {k ι T : Type*} [Field k] [Finite ι] [CommRing T]
    [Algebra (MvPolynomial ι k) T] [Algebra k T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FiniteType k T] (ζ : Ideal T) [ζ.IsPrime]
    (hD : ζ.comap (algebraMap (MvPolynomial ι k) T) = ⊥) :
    ∃ g : MvPolynomial ι k, g ≠ 0 ∧ ∀ (Q : Ideal T) [Q.IsPrime] (hζ : ζ ≤ Q),
      algebraMap (MvPolynomial ι k) T g ∉ Q →
      ringKrullDim (Localization.AtPrime (Q.under (MvPolynomial ι k))) ≤ ringKrullDim (locQuot ζ Q hζ) :=
  exists_ringKrullDim_loc_le_locQuot_aux ζ hD

end KLOS.Bertini.SmoothCI.S2

end
