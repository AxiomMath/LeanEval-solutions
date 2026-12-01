module

public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Basic
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.Projective
public import LeanEval.Chowla.ChowlaDraft.ShortInterval.BadPointCount
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationDiscreteValuation

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# N1-data, d1: the base `S` of the specialization (node N1-data)

`S = Spec 𝒪^{sh}_{𝔸¹,0}` is the strict henselization of the `c`-line `𝔸¹ = Spec k[c]` at the geometric
point `0`, mapped to the base `𝔸² = Spec k[c₁, c₂]` of the pencil by `c ↦ (1, c)`
(the pencil `f + c T^t`).  We also fix a geometric generic point `η : T ⟶ S` and the special point
`s₀ : Spec k ⟶ S`.  The `SpecializationSetup` fields `trait`, `generic`, `special` for these data are the
lemmas `exists_trait`, `generic_isGenericPoint`, `isClosedImmersion_specialPoint`.

References: Stacks `HenselianRings/StrictHenselizationDiscreteValuation.lean` (Stacks 0AP3);
`BLUEPRINT-N1.md`, section N1-data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaDraft
namespace LocalModel

section BadSet

variable {k : Type u} [Field k]

/-- The bad points of the pencil at `c = 0`: coefficient vectors `h₀` of polynomials of degree `< t`
such that `f + h₀` vanishes at more than `t` of the roots `αs`. -/
def BadSet (αs : Multiset k) (f : Polynomial k) (t : ℕ) : Type u :=
  {h₀ : Fin t → k // t < Multiset.card (badRoots αs f h₀)}

open Polynomial in
/-- The monic polynomial `∏_{α ∈ αs} (X - α)`. -/
noncomputable def rootPoly (αs : Multiset k) : Polynomial k := (αs.map fun α => Polynomial.X - Polynomial.C α).prod

open Polynomial in
/-- `rootPoly αs` is monic. -/
theorem rootPoly_monic (αs : Multiset k) : (rootPoly αs).Monic :=
  monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

open Polynomial in
/-- The roots of `rootPoly αs` are exactly the multiset `αs`. -/
theorem rootPoly_roots (αs : Multiset k) : (rootPoly αs).roots = αs :=
  roots_multiset_prod_X_sub_C αs

open Polynomial in
/-- The degree of `rootPoly αs` is the cardinality of `αs`. -/
theorem rootPoly_natDegree (αs : Multiset k) : (rootPoly αs).natDegree = Multiset.card αs :=
  natDegree_multiset_prod_X_sub_C_eq_card αs

open Polynomial in
/-- `rootPoly αs` splits over `k`. -/
theorem rootPoly_splits (αs : Multiset k) : (rootPoly αs).Splits := by
  rw [splits_iff_card_roots, rootPoly_roots, rootPoly_natDegree]

open Polynomial in
/-- If `αs` has no repeated elements, then `rootPoly αs` is squarefree. -/
theorem rootPoly_squarefree {αs : Multiset k} (hnd : αs.Nodup) : Squarefree (rootPoly αs) :=
  ((nodup_roots_iff_of_splits (rootPoly_monic αs).ne_zero (rootPoly_splits αs)).1
    (by rw [rootPoly_roots]; exact hnd)).squarefree

open Polynomial in
/-- The degree of `gcd(p, ∏ (X - α))` is the number of roots `α ∈ αs` of `p` (for `αs` nodup). -/
theorem natDegree_gcd_rootPoly [DecidableEq k] {αs : Multiset k} (hnd : αs.Nodup) (p : Polynomial k)
    [DecidablePred fun α => Polynomial.eval α p = 0] :
    (EuclideanDomain.gcd p (rootPoly αs)).natDegree =
      Multiset.card (αs.filter fun α => p.eval α = 0) := by
  have hg0 := (rootPoly_monic αs).ne_zero
  set G := EuclideanDomain.gcd p (rootPoly αs) with hG
  have hGg : G ∣ rootPoly αs := EuclideanDomain.gcd_dvd_right _ _
  have hG0 : G ≠ 0 := fun h => hg0 (zero_dvd_iff.1 (h ▸ hGg))
  have hGs : G.Splits := (rootPoly_splits αs).of_dvd hg0 hGg
  set F := αs.filter fun α => p.eval α = 0 with hF
  have hGp : G ∣ p := EuclideanDomain.gcd_dvd_left _ _
  have hle : G.roots ≤ αs := by
    rw [← rootPoly_roots αs]; exact roots.le_of_dvd hg0 hGg
  have hFnd : F.Nodup := hnd.filter _
  apply le_antisymm
  · rw [← (splits_iff_card_roots.1 hGs)]
    apply Multiset.card_le_card
    rw [Multiset.le_iff_subset (Multiset.nodup_of_le hle hnd)]
    intro a ha
    rw [hF, Multiset.mem_filter]
    refine ⟨Multiset.subset_of_le hle ha, ?_⟩
    have hr := (mem_roots hG0).1 ha
    obtain ⟨c, hc⟩ := hGp
    rw [hc, Polynomial.eval_mul, hr.eq_zero, zero_mul]
  · set d : Polynomial k := (F.map fun α => Polynomial.X - Polynomial.C α).prod with hd
    have hdm : d.Monic := monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    have hdsp : d.Splits := by
      rw [splits_iff_card_roots, hd, roots_multiset_prod_X_sub_C, natDegree_multiset_prod_X_sub_C_eq_card]
    have hdr : d.roots = F := roots_multiset_prod_X_sub_C F
    have hdg : d ∣ rootPoly αs :=
      Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (Multiset.filter_le _ _))
    have hdp : d ∣ p := by
      by_cases hp0 : p = 0
      · rw [hp0]; exact dvd_zero _
      · apply hdsp.dvd_of_roots_le_roots hdm.ne_zero
        rw [hdr, Multiset.le_iff_subset hFnd]
        intro a ha
        rw [hF, Multiset.mem_filter] at ha
        exact (mem_roots hp0).2 ha.2
    have hdG : d ∣ G := EuclideanDomain.dvd_gcd hdp hdg
    have := hdm.natDegree_le_of_dvd hG0 hdG
    rw [hd, natDegree_multiset_prod_X_sub_C_eq_card] at this
    exact this

open Polynomial in
/-- The polynomial `∑_j h₀_j X^j` attached to a coefficient vector. -/
noncomputable def coeffPoly {t : ℕ} (h₀ : Fin t → k) : Polynomial k :=
  ∑ j : Fin t, Polynomial.C (h₀ j) * Polynomial.X ^ (j : ℕ)

open Polynomial in
/-- The polynomial `coeffPoly h₀` has degree `< t`. -/
theorem coeffPoly_degree_lt {t : ℕ} (h₀ : Fin t → k) : (coeffPoly h₀).degree < t :=
  degree_sum_fin_lt h₀

open Polynomial in
/-- `coeffPoly` is injective: a coefficient vector is determined by its polynomial. -/
theorem coeffPoly_injective {t : ℕ} : Function.Injective (coeffPoly (k := k) (t := t)) := by
  intro a b h
  funext j
  have := congrArg (fun p => p.coeff (j : ℕ)) h
  simpa [coeffPoly, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj] using this

open Polynomial in
/-- Evaluation of `f + coeffPoly h₀` at `a` is the evaluation of `f` at `a` plus the evaluation of `coeffPoly h₀`. -/
theorem eval_add_coeffPoly {t : ℕ} (f : Polynomial k) (h₀ : Fin t → k) (a : k) :
    (f + coeffPoly h₀).eval a = f.eval a + ∑ j : Fin t, h₀ j * a ^ (j : ℕ) := by
  simp [coeffPoly, eval_finset_sum]

open Polynomial in
/-- The degree of `gcd (f + h₀, ∏(X - α))` is the number of roots `α ∈ αs` at which `f + h₀` vanishes (the "bad roots"); this relates the `BadSet` condition to a gcd degree. -/
theorem natDegree_gcd_eq_card_badRoots [DecidableEq k] {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ}
    (h₀ : Fin t → k) :
    (EuclideanDomain.gcd (f + coeffPoly h₀) (rootPoly αs)).natDegree =
      Multiset.card (badRoots αs f h₀) := by
  classical
  rw [natDegree_gcd_rootPoly hnd]
  unfold badRoots
  simp only [eval_add_coeffPoly]
  congr

open Polynomial in
/-- There are only finitely many bad points (`ShortInterval.BadPointCount`,
`finite_bad_polynomials`, transported along `h₀ ↦ ∑ h₀_j T^j`). -/
theorem finite_badSet [IsAlgClosed k] {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k)
    (t : ℕ) : Finite (BadSet αs f t) := by
  classical
  rcases Multiset.empty_or_exists_mem αs with h0 | ⟨α, hα⟩
  · subst h0
    haveI : IsEmpty (BadSet (0 : Multiset k) f t) :=
      ⟨fun x => by have := x.2; simp [badRoots] at this⟩
    infer_instance
  · have hfin := ChowlaAndTwinPrimeOverFqT.finite_bad_polynomials (rootPoly_squarefree hnd)
      rfl (by rw [rootPoly_roots, rootPoly_natDegree])
      (α := α) ((mem_roots (rootPoly_monic αs).ne_zero).1 (by rw [rootPoly_roots]; exact hα)) f t
    haveI := hfin.to_subtype
    exact Finite.of_injective
      (fun x : BadSet αs f t => (⟨coeffPoly x.1, coeffPoly_degree_lt _, by
        rw [natDegree_gcd_eq_card_badRoots hnd]; exact x.2⟩ :
          {h : Polynomial k | h.degree < t ∧ t < (EuclideanDomain.gcd (f + h) (rootPoly αs)).natDegree}))
      (fun x y hxy => Subtype.ext (coeffPoly_injective (congrArg Subtype.val hxy)))

end BadSet

namespace PencilData

open Kummer

variable (k : Type u) [Field k]

/-- The embedding `σ : 𝔸¹_c ⟶ 𝔸²_{c₁,c₂}`, `c ↦ (1, c)` (the pencil `f + c T^t`):
on rings `c₁ ↦ 1`, `c₂ ↦ c`. -/
noncomputable def sigma : affLine k ⟶ Pencil.pencilBase k :=
  Spec.map (CommRingCat.ofHom
    (MvPolynomial.aeval (R := k) (S₁ := Polynomial k) ![1, Polynomial.X]).toRingHom)

/-- The geometric point `0` of the `c`-line. -/
noncomputable def zeroPoint [IsAlgClosed k] : GeometricPoint (affLine k) where
  residueField := k
  hom := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))

/-- A big étale site containing the `c`-line. -/
noncomputable def lineSite : BigEtaleSite.{u} := BigEtaleSite.containing (affLine k)

/-- The big étale site `lineSite k` contains the affine line `affLine k`. -/
lemma lineSite_contains : (lineSite k).Contains (affLine k) := BigEtaleSite.contains_containing _

variable [IsAlgClosed k]

/-- **d1. The base** `S = Spec 𝒪^{sh}_{𝔸¹,0}`: the strict henselization of the `c`-line at `0`. -/
noncomputable abbrev baseS : Scheme.{u} :=
  strictHenselization (lineSite k) (affLine k) (lineSite_contains k) (zeroPoint k)

/-- The structure map `S ⟶ 𝔸¹_c`. -/
noncomputable def baseToLine : baseS k ⟶ affLine k :=
  strictHenselizationToBase (lineSite k) (affLine k) (lineSite_contains k) (zeroPoint k)

/-- The composite `S ⟶ 𝔸¹ ⟶ 𝔸²`, `c ↦ (1, c)`. -/
noncomputable def baseToPencilBase : baseS k ⟶ Pencil.pencilBase k := baseToLine k ≫ sigma k

/-- The special point `s₀ : Spec k ⟶ S`. -/
noncomputable def specialPoint : Spec (CommRingCat.of k) ⟶ baseS k :=
  geometricPointToStrictHenselization (lineSite k) (affLine k) (lineSite_contains k) (zeroPoint k)

/-- The image of the closed point of `zeroPoint k` in the `c`-line is a nonzero prime. -/
lemma zeroPoint_image_ne_bot :
    ((zeroPoint k).hom (IsLocalRing.closedPoint (zeroPoint k).residueField)).asIdeal ≠ ⊥ := by
  intro h
  have hmem : (Polynomial.X : Polynomial k) ∈
      ((zeroPoint k).hom (IsLocalRing.closedPoint (zeroPoint k).residueField)).asIdeal := by
    have h0 : (zeroPoint k).hom (IsLocalRing.closedPoint (zeroPoint k).residueField) =
        Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))
          (IsLocalRing.closedPoint k) := rfl
    rw [h0]
    show Polynomial.X ∈ (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : k))
      (IsLocalRing.closedPoint k)).asIdeal
    simp [IsLocalRing.closedPoint]
  rw [h] at hmem
  exact Polynomial.X_ne_zero hmem

/-- The local ring of the `c`-line at the image of `0` is a noetherian domain and a discrete
valuation ring (localization of the PID `k[c]` at the nonzero prime `(c)`). -/
lemma stalk_zeroPoint_dvr :
    IsNoetherianRing ↥((affLine k).presheaf.stalk
      ((zeroPoint k).hom (IsLocalRing.closedPoint (zeroPoint k).residueField))) ∧
    IsDomain ↥((affLine k).presheaf.stalk
      ((zeroPoint k).hom (IsLocalRing.closedPoint (zeroPoint k).residueField))) ∧
    IsDiscreteValuationRing ↥((affLine k).presheaf.stalk
      ((zeroPoint k).hom (IsLocalRing.closedPoint (zeroPoint k).residueField))) := by
  set x : PrimeSpectrum (Polynomial k) :=
    (zeroPoint k).hom (IsLocalRing.closedPoint (zeroPoint k).residueField) with hx
  letI : Algebra (Polynomial k) ((affLine k).presheaf.stalk x) :=
    StructureSheaf.stalkAlgebra (Polynomial k) x
  haveI : IsLocalization.AtPrime ((affLine k).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (Polynomial k) x
  haveI : x.asIdeal.IsPrime := x.isPrime
  have hne : x.asIdeal ≠ ⊥ := zeroPoint_image_ne_bot k
  haveI := IsLocalization.isNoetherianRing x.asIdeal.primeCompl
    ((affLine k).presheaf.stalk x) inferInstance
  haveI : IsDomain ((affLine k).presheaf.stalk x) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors ((affLine k).presheaf.stalk x) x.asIdeal.primeCompl_le_nonZeroDivisors
  exact ⟨inferInstance, inferInstance,
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (A := Polynomial k) hne _⟩

/-- `S` is the spectrum of a strictly henselian discrete valuation ring (Stacks 0AP3: the strict
henselization of the DVR `k[c]_{(c)}`; `isDomain_and_isDiscreteValuationRing_etaleLocalRing`). -/
theorem exists_trait : ∃ (R : CommRingCat.{u}) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
    (_ : HenselianLocalRing R) (_ : IsSepClosed (IsLocalRing.ResidueField R)),
    Nonempty (baseS k ≅ Spec R) := by
  obtain ⟨h1, h2, h3⟩ := stalk_zeroPoint_dvr k
  haveI := h1
  haveI := h2
  haveI := h3
  obtain ⟨hd, hv⟩ := isDomain_and_isDiscreteValuationRing_etaleLocalRing (lineSite k) (affLine k)
    (lineSite_contains k) (zeroPoint k)
  have hsh := etaleLocalRing_strictHenselian (lineSite k) (affLine k) (lineSite_contains k)
    (zeroPoint k)
  exact ⟨CommRingCat.of (etaleLocalRing (lineSite k) (affLine k) (lineSite_contains k)
    (zeroPoint k)), hd, hv, hsh.toHenselianLocalRing, hsh.toIsSepClosed, ⟨Iso.refl _⟩⟩

/-- The special point is a closed immersion (it is the closed point of the strictly henselian local
scheme `S`, with residue field `k`). -/
theorem isClosedImmersion_specialPoint : IsClosedImmersion (specialPoint k) := by
  apply IsClosedImmersion.spec_of_surjective
  set ε := structureSheafStalkToGeometricField (lineSite k) (affLine k) (lineSite_contains k)
    (zeroPoint k)
  set η := structureSheafStalkFromLocalRing (lineSite k) (affLine k) (lineSite_contains k)
    (zeroPoint k)
  have hcomp := ofHom_toGeometricField_comp_fromLocalRing (lineSite k) (affLine k)
    (lineSite_contains k) (zeroPoint k)
  have hsurj : Function.Surjective (Scheme.stalkClosedPointTo (zeroPoint k).hom) := by
    have h := Scheme.germ_stalkClosedPointTo_Spec
      (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))
    have h2 : Function.Surjective
        ((Spec (CommRingCat.of (Polynomial k))).presheaf.germ ⊤ _ trivial ≫
          Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom
            (Polynomial.evalRingHom (0 : k))))) := by
      rw [h]
      have : Function.Surjective (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) :=
        fun a => ⟨Polynomial.C a, by simp⟩
      exact this.comp (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.surjective
    exact Function.Surjective.of_comp h2
  rw [← hcomp] at hsurj
  exact Function.Surjective.of_comp hsurj

/-- Some point of `S` is the generic point: `S` is the spectrum of a domain. -/
theorem exists_genericPoint_of_baseS : ∃ q : baseS k, IsGenericPoint q (Set.univ : Set (baseS k)) := by
  obtain ⟨h1, h2, h3⟩ := stalk_zeroPoint_dvr k
  haveI := h1
  haveI := h2
  haveI := h3
  obtain ⟨hd, -⟩ := isDomain_and_isDiscreteValuationRing_etaleLocalRing (lineSite k) (affLine k)
    (lineSite_contains k) (zeroPoint k)
  exact ⟨genericPoint (baseS k), genericPoint_spec _⟩

/-- A geometric generic point of `S` (an algebraic closure of the function field). -/
noncomputable def genericGeometricPoint : GeometricPoint (baseS k) :=
  geometricPointOver _ (exists_genericPoint_of_baseS k).choose

/-- The geometric generic point `T = Spec Ω`. -/
noncomputable abbrev baseT : Scheme.{u} := (genericGeometricPoint k).source

/-- The geometric generic point `η : T ⟶ S`. -/
noncomputable abbrev baseη : baseT k ⟶ baseS k := (genericGeometricPoint k).hom

/-- `baseη k p` is the generic point of the base scheme `baseS k`. -/
theorem baseη_isGenericPoint (p : baseT k) : IsGenericPoint (baseη k p) (Set.univ : Set (baseS k)) := by
  have h := geometricPointOver_apply (baseS k) (exists_genericPoint_of_baseS k).choose p
  refine h ▸ ?_
  exact (exists_genericPoint_of_baseS k).choose_spec

end PencilData
end LocalModel
end ChowlaDraft
