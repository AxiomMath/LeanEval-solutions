module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Glue.SplitAlg

set_option maxSynthPendingDepth 3

/-!
# Scheme translation for `Split.split_of_isSplitAlg`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Split.Glue

variable {X Y : Scheme.{u}} (π : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
  (hV : IsAffineOpen (π ⁻¹ᵁ U))

theorem fromSpec_map (q : PrimeSpectrum Γ(Y, π ⁻¹ᵁ U)) :
    π (hV.fromSpec q) =
      hU.fromSpec (PrimeSpectrum.comap (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom q) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec π hU hV le_rfl
  have h2 := congrArg (fun f : Spec Γ(Y, π ⁻¹ᵁ U) ⟶ X => f q) h
  simp only [Scheme.Hom.comp_apply] at h2
  exact h2.symm

include hU in
theorem fromSpec_inj (p q : PrimeSpectrum Γ(X, U)) (h : hU.fromSpec p = hU.fromSpec q) :
    p = q :=
  hU.fromSpec.isOpenEmbedding.injective h

include hU in
theorem primeIdealOf_fromSpec (p : PrimeSpectrum Γ(X, U)) (h : hU.fromSpec p ∈ U) :
    hU.primeIdealOf ⟨hU.fromSpec p, h⟩ = p :=
  fromSpec_inj hU _ _ (hU.fromSpec_primeIdealOf ⟨_, h⟩)

include hU in
theorem comap_primeIdealOf (c : Y) (hx : π c ∈ U) :
    PrimeSpectrum.comap (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom (hV.primeIdealOf ⟨c, hx⟩) =
      hU.primeIdealOf ⟨π c, hx⟩ := by
  apply fromSpec_inj hU
  rw [← fromSpec_map π hU hV, hV.fromSpec_primeIdealOf ⟨c, hx⟩,
    hU.fromSpec_primeIdealOf ⟨π c, hx⟩]

include hU hV in
theorem split_at_point (c : Y) (hx : π c ∈ U) (n : ℕ)
    [(hU.primeIdealOf ⟨π c, hx⟩).asIdeal.IsMaximal]
    (hs : KLOS.IsSplitAlg (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom
      (hU.primeIdealOf ⟨π c, hx⟩).asIdeal n) :
    Function.Bijective (π.residueFieldMap c) ∧
      Ideal.map (π.stalkMap c).hom (IsLocalRing.maximalIdeal (X.presheaf.stalk (π c))) =
        IsLocalRing.maximalIdeal (Y.presheaf.stalk c) := by
  letI : Algebra Γ(X, U) (X.presheaf.stalk (π c)) := (X.presheaf.germ U (π c) hx).hom.toAlgebra
  haveI := hU.isLocalization_stalk ⟨π c, hx⟩
  letI : Algebra Γ(Y, π ⁻¹ᵁ U) (Y.presheaf.stalk c) :=
    (Y.presheaf.germ (π ⁻¹ᵁ U) c hx).hom.toAlgebra
  haveI := hV.isLocalization_stalk ⟨c, hx⟩
  have hq : (hV.primeIdealOf ⟨c, hx⟩).asIdeal.comap (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom =
      (hU.primeIdealOf ⟨π c, hx⟩).asIdeal :=
    congrArg PrimeSpectrum.asIdeal (comap_primeIdealOf π hU hV c hx)
  have hψ : (π.stalkMap c).hom.comp (algebraMap Γ(X, U) (X.presheaf.stalk (π c))) =
      (algebraMap Γ(Y, π ⁻¹ᵁ U) (Y.presheaf.stalk c)).comp
        (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom := by
    ext a
    have := congrArg (fun f => f.hom a) (π.germ_stalkMap U c hx)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    have hid : π.appLE U (π ⁻¹ᵁ U) le_rfl = π.app U := by
      simp [Scheme.Hom.appLE]
    rw [hid]
    exact this
  obtain ⟨h1, h2⟩ := local_data (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom _ n hs _ hq _ _
    (π.stalkMap c).hom hψ
  exact ⟨h2, h1⟩

theorem closure_aux {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] (f : α → β)
    (hf : Topology.IsEmbedding f) (a : α) (ha : IsClosed ({a} : Set α)) (y : β)
    (hy : y ∈ closure {f a}) (hy' : y ∈ Set.range f) : y = f a := by
  obtain ⟨p, rfl⟩ := hy'
  have h1 : p ∈ closure {a} := by
    rw [hf.closure_eq_preimage_closure_image, Set.image_singleton]; exact hy
  rw [ha.closure_eq, Set.mem_singleton_iff] at h1
  rw [h1]

include hU hV in
theorem split_main [JacobsonSpace X] (m : Ideal Γ(X, U)) [hm : m.IsMaximal] (n : ℕ)
    (hs : KLOS.IsSplitAlg (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom m n) :
    ∃ t : X, t ∈ U ∧ IsClosed ({t} : Set X) ∧ KLOS.IsCompletelySplitAt π t ∧
      (π ⁻¹' {t}).Finite ∧ (π ⁻¹' {t}).ncard = n := by
  let m' : PrimeSpectrum Γ(X, U) := ⟨m, hm.isPrime⟩
  let t : X := hU.fromSpec m'
  have ht : t ∈ U := by
    have : t ∈ Set.range hU.fromSpec := Set.mem_range_self m'
    rw [hU.range_fromSpec] at this
    exact this
  have hpm : hU.primeIdealOf ⟨t, ht⟩ = m' := primeIdealOf_fromSpec hU m' ht
  have hclosed : IsClosed ({t} : Set X) := by
    apply isClosed_singleton_of_isLocallyClosed_singleton
    refine ⟨U, closure {t}, U.isOpen, isClosed_closure, ?_⟩
    ext y
    constructor
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨ht, subset_closure rfl⟩
    · rintro ⟨hyU, hyc⟩
      have hy : y ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hyU
      exact closure_aux hU.fromSpec hU.fromSpec.isOpenEmbedding.isEmbedding m'
        ((PrimeSpectrum.isClosed_singleton_iff_isMaximal m').2 hm) y hyc hy
  obtain ⟨f, hfinj, hfrange⟩ := fibre_param (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom m n hs
  have hfib : π ⁻¹' {t} = Set.range (fun i => hV.fromSpec (f i)) := by
    ext c
    constructor
    · intro hc
      have hc' : π c = t := hc
      have hx : π c ∈ U := hc' ▸ ht
      have hq : PrimeSpectrum.comap (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom (hV.primeIdealOf ⟨c, hx⟩)
          = m' := by
        rw [comap_primeIdealOf π hU hV c hx, ← hpm]
        congr 1
        exact Subtype.ext hc'
      have : hV.primeIdealOf ⟨c, hx⟩ ∈ Set.range f := by
        rw [hfrange]
        exact congrArg PrimeSpectrum.asIdeal hq
      obtain ⟨i, hi⟩ := this
      exact ⟨i, by show hV.fromSpec (f i) = c; rw [hi]; exact hV.fromSpec_primeIdealOf ⟨c, hx⟩⟩
    · rintro ⟨i, rfl⟩
      have : (f i) ∈ Set.range f := ⟨i, rfl⟩
      rw [hfrange] at this
      show π (hV.fromSpec (f i)) = t
      rw [fromSpec_map π hU hV]
      congr 1
      exact PrimeSpectrum.ext this
  have hginj : Function.Injective (fun i => hV.fromSpec (f i)) := fun i j h =>
    hfinj (fromSpec_inj hV _ _ h)
  refine ⟨t, ht, hclosed, ?_, ?_, ?_⟩
  · intro c hc
    have hc' : π c = t := hc
    have hx : π c ∈ U := hc' ▸ ht
    have hmm : (hU.primeIdealOf ⟨π c, hx⟩).asIdeal = m := by
      have : hU.primeIdealOf ⟨π c, hx⟩ = m' := by
        rw [← hpm]; congr 1; exact Subtype.ext hc'
      rw [this]
    haveI : (hU.primeIdealOf ⟨π c, hx⟩).asIdeal.IsMaximal := by rw [hmm]; exact hm
    have hs' : KLOS.IsSplitAlg (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom
        (hU.primeIdealOf ⟨π c, hx⟩).asIdeal n := by rw [hmm]; exact hs
    exact split_at_point π hU hV c hx n hs'
  · rw [hfib]; exact Set.finite_range _
  · rw [hfib, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hginj]
    simp

end KLOS.Split.Glue

end
