module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.GLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection.Krull
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection.PrimeMultiple
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeRegularSection
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
public import StacksFrontier.RingTheory.Serre.Defs
public import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic

set_option maxSynthPendingDepth 3

/-!
# (GC) An irreducible zero scheme meeting a curve reducedly is a prime divisor
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.GProofs

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

namespace PrimeZero

/-! ### Algebra -/

section Algebra

/-- **Unmixedness of a principal ideal in a normal domain.** If `p` is the unique minimal prime
over `(e)` and `(e)` agrees with `p` after inverting some element outside `p`, then `p = (e)`. -/
theorem prime_le_span_of_exists_mul_mem {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (e : A) (he : e ≠ 0) (p : Ideal A)
    [hp : p.IsPrime] (hep : e ∈ p) (hmin : ∀ q : Ideal A, q.IsPrime → e ∈ q → p ≤ q)
    (H : ∀ x ∈ p, ∃ s ∉ p, s * x ∈ Ideal.span {e}) : p ≤ Ideal.span {e} := by
  intro x hx
  by_contra hxe
  set m : A ⧸ Ideal.span {e} := Ideal.Quotient.mk _ x
  have hm : m ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A m hm
  have hPmem : P ∈ associatedPrimes A (A ⧸ Ideal.span {e}) := hP
  have hPprime : P.IsPrime := hP.isPrime
  have hP1 : P.height = 1 :=
    ((associatedPrimes_minimal_and_height_eq_one_and_iInf_localization_eq_bot
      (FractionRing A)).1 e he P hPmem).2
  have heP : e ∈ P := by
    refine hP.annihilator_le (Submodule.mem_annihilator.mpr fun n _ => ?_)
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective n
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hpP : p ≤ P := hmin P hPprime heP
  have hpheight : 1 ≤ p.height := by
    rw [ENat.one_le_iff_ne_zero]
    intro h0
    have hmin0 : p ∈ minimalPrimes A := Ideal.height_eq_zero_iff.1 h0
    have : p ≤ ⊥ := hmin0.2 ⟨inferInstance, bot_le⟩ bot_le
    exact he (by simpa using this hep)
  have hpeq : p = P := Ideal.eq_of_le_of_height_le p hpP (hP1.le.trans hpheight)
  obtain ⟨s, hsp, hs⟩ := H x hx
  apply hsp
  rw [hpeq]
  refine hle ?_
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
  change Ideal.Quotient.mk _ s * m = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact hs

/-- In a local ring, a radical ideal `P ⊔ (a)` with `a = u π ^ n`, `n ≥ 2`, `π` a nonunit
forces `π ∈ P`. -/
theorem mem_of_isRadical_sup_span {R : Type*} [CommRing R] [IsLocalRing R] (P : Ideal R)
    (a π u : R) (hu : IsUnit u) (n : ℕ) (hn : 2 ≤ n) (ha : a = u * π ^ n)
    (hπ : π ∈ IsLocalRing.maximalIdeal R) (hrad : (P ⊔ Ideal.span {a}).IsRadical) : π ∈ P := by
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have hπn : π ^ n ∈ P ⊔ Ideal.span {a} := by
    have : π ^ n = v * a := by rw [ha, ← mul_assoc, hv, one_mul]
    rw [this]
    exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a))
  have hπmem : π ∈ P ⊔ Ideal.span {a} := hrad ⟨n, hπn⟩
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hπmem
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  -- `π = y + x a`, so `π (1 - x u π ^ (n - 1)) = y ∈ P`
  have hn1 : π ^ (n - 1) ∈ IsLocalRing.maximalIdeal R := by
    refine Ideal.pow_mem_of_mem _ hπ _ (by omega)
  have hunit : IsUnit (1 - x * u * π ^ (n - 1)) := by
    have : x * u * π ^ (n - 1) ∈ IsLocalRing.maximalIdeal R :=
      Ideal.mul_mem_left _ _ hn1
    exact (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ this)
  have hπeq : π * (1 - x * u * π ^ (n - 1)) = y := by
    have hpow : π ^ n = π * π ^ (n - 1) := by
      rw [← pow_succ' π (n - 1), Nat.sub_add_cancel (by omega)]
    have : x * a = π - y := by rw [← hyz]; ring
    calc π * (1 - x * u * π ^ (n - 1)) = π - x * (u * π ^ n) := by rw [hpow]; ring
      _ = π - x * a := by rw [ha]
      _ = y := by rw [this]; ring
  have : π = y * hunit.unit⁻¹ := by
    rw [← hπeq, mul_assoc]; simp
  rw [this]
  exact Ideal.mul_mem_right _ _ hy

/-- In a unique factorization domain, a prime `π` with a power in `(a)` and dividing `a` gives
`a = u π ^ n` with `n ≥ 1`. -/
theorem exists_eq_unit_mul_pow {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {π a : R} (hπ : Prime π) (ha : a ≠ 0) (hdvd : π ∣ a) (k : ℕ)
    (hk : π ^ k ∈ Ideal.span {a}) : ∃ (n : ℕ) (u : R), 1 ≤ n ∧ IsUnit u ∧ a = u * π ^ n := by
  obtain ⟨n, a', hna, rfl⟩ := WfDvdMonoid.max_power_factor ha hπ.irreducible
  have ha' : a' ≠ 0 := fun h => ha (by simp [h])
  have hunit : IsUnit a' := by
    by_contra hu
    obtain ⟨f, hf, hfd⟩ := WfDvdMonoid.exists_irreducible_factor hu ha'
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hk
    have hfk : f ∣ π ^ k := by
      rw [← hr]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hfd _) _
    have hfp : f ∣ π := (UniqueFactorizationMonoid.irreducible_iff_prime.1 hf).dvd_of_dvd_pow hfk
    have hass : Associated f π := hf.associated_of_dvd hπ.irreducible hfp
    exact hna (hass.symm.dvd.trans hfd)
  refine ⟨n, a', ?_, hunit, by rw [mul_comm]⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (by simpa using hdvd) hna
  · exact hn

/-- If a prime `p ≤ Q` becomes contained in `(e)` after localizing at `Q`, then `(e)` is `p` up to
an element outside `Q`. -/
theorem exists_mul_mem_of_map_le {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
    (Q : Ideal A) [Q.IsPrime] [IsLocalization.AtPrime S Q] (p : Ideal A) (hpQ : p ≤ Q) (e : A)
    (h : p.map (algebraMap A S) ≤ (Ideal.span {e}).map (algebraMap A S)) :
    ∀ x ∈ p, ∃ s ∉ p, s * x ∈ Ideal.span {e} := by
  intro x hx
  have hmem : algebraMap A S x ∈ (Ideal.span {e}).map (algebraMap A S) :=
    h (Ideal.mem_map_of_mem _ hx)
  obtain ⟨⟨y, m⟩, hm⟩ := (IsLocalization.mem_map_algebraMap_iff Q.primeCompl S).1 hmem
  have hm' : algebraMap A S (x * (m : A)) = algebraMap A S (y : A) := by
    rw [map_mul]; exact hm
  obtain ⟨t, ht⟩ := IsLocalization.exists_of_eq (M := Q.primeCompl) hm'
  refine ⟨t * m, fun hs => ?_, ?_⟩
  · exact (t * m).2 (hpQ hs)
  · have : (t : A) * (x * m) = t * y := by simpa [mul_comm] using ht
    have h2 : (t : A) * m * x = t * y := by rw [← this]; ring
    show (t : A) * m * x ∈ _
    rw [h2]
    exact Ideal.mul_mem_left _ _ y.2

end Algebra

/-! ### Ideal sheaves -/

section Scheme

open Limits

theorem isRadical_sup_of_isReduced_pullback (C I : X.IdealSheafData) (W : X.affineOpens)
    (h : IsReduced (pullback C.subschemeι I.subschemeι)) :
    (I.ideal W ⊔ C.ideal W).IsRadical := by
  haveI : IsReduced (I.comap C.subschemeι).subscheme :=
    ObjectProperty.prop_of_iso IsReduced (Scheme.IdealSheafData.comapIso I C.subschemeι).symm h
  let V : C.subscheme.affineOpens := ⟨C.subschemeι ⁻¹ᵁ W.1, W.2.preimage _⟩
  have h1 : ((I.comap C.subschemeι).ideal V).IsRadical := by
    have : IsReduced Γ((I.comap C.subschemeι).subscheme,
        (I.comap C.subschemeι).subschemeι ⁻¹ᵁ V.1) := inferInstance
    let e := (I.comap C.subschemeι).subschemeObjIso V
    have : IsReduced (Γ(C.subscheme, V.1) ⧸ (I.comap C.subschemeι).ideal V) :=
      isReduced_of_injective e.commRingCatIsoToRingEquiv.symm.toRingHom
        e.commRingCatIsoToRingEquiv.symm.injective
    exact (Ideal.isRadical_iff_quotient_reduced _).2 this
  rw [Stacks.IdealSheaf.ideal_comap_appLE I C.subschemeι W V le_rfl] at h1
  have hφ : C.subschemeι.appLE W.1 V.1 le_rfl = C.subschemeι.app W.1 := by
    simp only [Scheme.Hom.appLE]
    erw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  rw [hφ] at h1
  set φ := (C.subschemeι.app W.1).hom with hφdef
  have hsurj : Function.Surjective φ := C.subschemeι_app_surjective W
  have hker : RingHom.ker φ = C.ideal W := C.ker_subschemeι_app W
  have h2 : Ideal.comap φ (Ideal.map φ (I.ideal W)) = I.ideal W ⊔ C.ideal W := by
    rw [Ideal.comap_map_of_surjective φ hsurj, ← hker, RingHom.ker_eq_comap_bot]
  rw [← h2]
  intro x hx
  rw [Ideal.mem_comap]
  have : φ x ∈ (Ideal.map φ (I.ideal W)).radical := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by simpa using hn⟩
  exact h1 this

theorem mem_primeIdealOf_iff_notMem_basicOpen {W : X.Opens} (hW : IsAffineOpen W) (x : W)
    (s : Γ(X, W)) : s ∈ (hW.primeIdealOf x).asIdeal ↔ (x : X) ∉ X.basicOpen s := by
  have key : (x : X) ∈ X.basicOpen s ↔ s ∉ (hW.primeIdealOf x).asIdeal := by
    rw [← PrimeSpectrum.mem_basicOpen s (hW.primeIdealOf x),
      ← hW.fromSpec_preimage_basicOpen s]
    exact (congrArg (· ∈ X.basicOpen s) (hW.fromSpec_primeIdealOf x).symm).to_iff
  rw [key, not_not]

/-- A point of an affine open lies in the support of an ideal sheaf iff the ideal on the open is
contained in its prime. -/
theorem mem_support_iff_le_primeIdealOf (I : X.IdealSheafData) {W : X.affineOpens} {x : X}
    (hx : x ∈ W.1) : x ∈ I.support ↔ I.ideal W ≤ (W.2.primeIdealOf ⟨x, hx⟩).asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, Scheme.mem_zeroLocus_iff]
  constructor
  · intro h s hs
    exact (mem_primeIdealOf_iff_notMem_basicOpen W.2 ⟨x, hx⟩ s).2 (h s hs)
  · intro h s hs
    exact (mem_primeIdealOf_iff_notMem_basicOpen W.2 ⟨x, hx⟩ s).1 (h hs)

/-- The specialization order on an affine open is the order on primes. -/
theorem specializes_iff_primeIdealOf_le {U : X.Opens} (hU : IsAffineOpen U) (y z : U) :
    (y : X) ⤳ (z : X) ↔ (hU.primeIdealOf y).asIdeal ≤ (hU.primeIdealOf z).asIdeal := by
  have hind : Topology.IsInducing hU.fromSpec.base := hU.fromSpec.isOpenEmbedding.isInducing
  have h1 : hU.fromSpec (hU.primeIdealOf y) ⤳ hU.fromSpec (hU.primeIdealOf z)
      ↔ hU.primeIdealOf y ⤳ hU.primeIdealOf z := hind.specializes_iff
  rw [hU.fromSpec_primeIdealOf y, hU.fromSpec_primeIdealOf z] at h1
  rw [h1, ← PrimeSpectrum.le_iff_specializes, PrimeSpectrum.asIdeal_le_asIdeal]

/-- Every prime of the sections over an affine open is the prime of a point of it. -/
theorem exists_point_primeIdealOf {W : X.Opens} (hW : IsAffineOpen W) (q : PrimeSpectrum Γ(X, W)) :
    ∃ (y : X) (hy : y ∈ W), hW.primeIdealOf ⟨y, hy⟩ = q := by
  have hyW : hW.fromSpec q ∈ W := hW.range_fromSpec.subset ⟨q, rfl⟩
  refine ⟨hW.fromSpec q, hyW, ?_⟩
  have : IsOpenImmersion hW.fromSpec := hW.isOpenImmersion_fromSpec
  exact hW.fromSpec.isOpenEmbedding.injective (hW.fromSpec_primeIdealOf ⟨hW.fromSpec q, hyW⟩)

/-- **The multiplicity-one step.** On an affine open `W` where `I` is generated by `e`, with `ξ` the
generic point of the support of `I`, `c` a point outside the support, and `z` a regular point of
the support in the closure of `c`: if `I ∩ closure{c}` is reduced then `(e)` coincides with the
prime of `ξ` after inverting an element outside the prime of `z`. -/
theorem exists_mul_mem_of_regular [IsNormal X] (I : X.IdealSheafData) (W : X.affineOpens)
    (e : Γ(X, W.1)) (hIe : I.ideal W = Ideal.span {e}) (ξ c z : X) (hξW : ξ ∈ W.1)
    (hcW : c ∈ W.1) (hzW : z ∈ W.1) (hξS : ξ ∈ I.support) (hS : ∀ y ∈ I.support, ξ ⤳ y)
    (hcS : c ∉ I.support) (hξz : ξ ⤳ z) (hcz : c ⤳ z) (hheight : coheight ξ = 1)
    (hzreg : IsRegularLocalRing (X.presheaf.stalk z))
    (hrad : ((Stacks.Chow.integralComponentAt c).ideal W ⊔ I.ideal W).IsRadical) :
    ∀ x ∈ (W.2.primeIdealOf ⟨ξ, hξW⟩).asIdeal, ∃ s ∉ (W.2.primeIdealOf ⟨ξ, hξW⟩).asIdeal,
      s * x ∈ Ideal.span {e} := by
  classical
  haveI : Nonempty W.1 := ⟨⟨ξ, hξW⟩⟩
  haveI : IsDomain Γ(X, W.1) := IsIntegral.component_integral _
  have hWa := W.2
  set pξ := hWa.primeIdealOf ⟨ξ, hξW⟩ with hpξ
  set pz := hWa.primeIdealOf ⟨z, hzW⟩ with hpz
  set pc := hWa.primeIdealOf ⟨c, hcW⟩ with hpc
  have hpq : pξ.asIdeal ≤ pz.asIdeal :=
    (specializes_iff_primeIdealOf_le hWa
      ⟨ξ, hξW⟩ ⟨z, hzW⟩).1 hξz
  have hcq : pc.asIdeal ≤ pz.asIdeal :=
    (specializes_iff_primeIdealOf_le hWa
      ⟨c, hcW⟩ ⟨z, hzW⟩).1 hcz
  have hep : e ∈ pξ.asIdeal := by
    have := (mem_support_iff_le_primeIdealOf I hξW).1 hξS
    rw [hIe] at this
    exact this (Ideal.mem_span_singleton_self e)
  have hepc : e ∉ pc.asIdeal := fun h => hcS ((mem_support_iff_le_primeIdealOf I hcW).2
    (by rw [hIe, Ideal.span_singleton_le_iff_mem]; exact h))
  have he0 : e ≠ 0 := fun h => hepc (h ▸ zero_mem _)
  have hmin : ∀ q : Ideal Γ(X, W.1), q.IsPrime → e ∈ q → pξ.asIdeal ≤ q := by
    intro q hq heq
    obtain ⟨y, hy, hyq⟩ := exists_point_primeIdealOf hWa ⟨q, hq⟩
    have hyq' : (hWa.primeIdealOf ⟨y, hy⟩).asIdeal = q := by rw [hyq]
    have hyS : y ∈ I.support := (mem_support_iff_le_primeIdealOf I hy).2
      (by rw [hIe, Ideal.span_singleton_le_iff_mem, hyq']; exact heq)
    rw [← hyq']
    exact (specializes_iff_primeIdealOf_le hWa
      ⟨ξ, hξW⟩ ⟨y, hy⟩).1 (hS y hyS)
  have hpheight : pξ.asIdeal.height = 1 := by
    letI : Algebra Γ(X, W.1) (X.presheaf.stalk ξ) := X.presheaf.algebra_section_stalk ⟨ξ, hξW⟩
    have h := (hWa.isLocalization_stalk ⟨ξ, hξW⟩).ringKrullDim_eq_height
    rw [ringKrullDim_stalk_eq_coheight, hheight] at h
    exact_mod_cast h.symm
  letI : Algebra Γ(X, W.1) (X.presheaf.stalk z) := X.presheaf.algebra_section_stalk ⟨z, hzW⟩
  haveI hloc : IsLocalization.AtPrime (X.presheaf.stalk z) pz.asIdeal :=
    hWa.isLocalization_stalk ⟨z, hzW⟩
  haveI : IsLocalization pz.asIdeal.primeCompl (X.presheaf.stalk z) := hloc
  haveI := hzreg
  haveI : UniqueFactorizationMonoid (X.presheaf.stalk z) :=
    IsRegularLocalRing.uniqueFactorizationMonoid _
  have hdisj : Disjoint (pz.asIdeal.primeCompl : Set Γ(X, W.1)) pξ.asIdeal :=
    Set.disjoint_left.mpr fun r hrq hrp => hrq (hpq hrp)
  have hdisjc : Disjoint (pz.asIdeal.primeCompl : Set Γ(X, W.1)) pc.asIdeal :=
    Set.disjoint_left.mpr fun r hrq hrp => hrq (hcq hrp)
  have hpRprime : (pξ.asIdeal.map (algebraMap Γ(X, W.1) (X.presheaf.stalk z))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint pz.asIdeal.primeCompl (X.presheaf.stalk z) pξ.asIdeal pξ.2 hdisj
  have hpRheight : (pξ.asIdeal.map (algebraMap Γ(X, W.1) (X.presheaf.stalk z))).height = 1 := by
    rw [IsLocalization.height_map_of_disjoint pz.asIdeal.primeCompl pξ.asIdeal hdisj, hpheight]
  haveI := hpRprime
  have hprinc := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hpRheight
  set π := Submodule.IsPrincipal.generator (pξ.asIdeal.map (algebraMap Γ(X, W.1) (X.presheaf.stalk z))) with hπdef
  have hπspan : Ideal.span {π} = pξ.asIdeal.map (algebraMap Γ(X, W.1) (X.presheaf.stalk z)) :=
    Ideal.span_singleton_generator _
  have hinj : Function.Injective (algebraMap Γ(X, W.1) (X.presheaf.stalk z)) :=
    IsLocalization.injective (X.presheaf.stalk z) pz.asIdeal.primeCompl_le_nonZeroDivisors
  set a := algebraMap Γ(X, W.1) (X.presheaf.stalk z) e with hadef
  have ha0 : a ≠ 0 := fun h => he0 ((map_eq_zero_iff _ hinj).1 h)
  have hπ0 : π ≠ 0 := by
    intro h
    have : a ∈ pξ.asIdeal.map (algebraMap Γ(X, W.1) (X.presheaf.stalk z)) := Ideal.mem_map_of_mem _ hep
    rw [← hπspan, h, Ideal.span_singleton_eq_bot.2 rfl] at this
    exact ha0 (by simpa using this)
  have hπprime : Prime π := (Ideal.span_singleton_prime hπ0).1 (hπspan ▸ hpRprime)
  have hπa : π ∣ a := by
    have : a ∈ Ideal.span {π} := hπspan ▸ Ideal.mem_map_of_mem _ hep
    exact Ideal.mem_span_singleton.1 this
  have hπrad : π ∈ (Ideal.span {a}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨hJa, hJ⟩
    have hq' : (Ideal.comap (algebraMap Γ(X, W.1) (X.presheaf.stalk z)) J).IsPrime := Ideal.comap_isPrime _ _
    have heJ : e ∈ Ideal.comap (algebraMap Γ(X, W.1) (X.presheaf.stalk z)) J :=
      hJa (Ideal.mem_span_singleton_self a)
    have := hmin _ hq' heJ
    have h2 : pξ.asIdeal.map (algebraMap Γ(X, W.1) (X.presheaf.stalk z)) ≤ J :=
      (Ideal.map_mono this).trans Ideal.map_comap_le
    exact h2 (hπspan ▸ Ideal.mem_span_singleton_self π)
  obtain ⟨k, hk⟩ := hπrad
  obtain ⟨n, u, hn1, hu, hau⟩ := exists_eq_unit_mul_pow hπprime ha0 hπa k hk
  have hπmax : π ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    apply hpRprime.ne_top
    rw [← hπspan]
    exact Ideal.span_singleton_eq_top.2 hunit
  have hn : n = 1 := by
    by_contra hn
    have hn2 : 2 ≤ n := by omega
    have hCW : (Stacks.Chow.integralComponentAt c).ideal W = pc.asIdeal :=
      Stacks.Divisors.ideal_vanishingIdeal_closure_singleton c W hWa hcW
    rw [hCW, hIe] at hrad
    have hradR : (pc.asIdeal.map (algebraMap Γ(X, W.1) (X.presheaf.stalk z)) ⊔ Ideal.span {a}).IsRadical := by
      have h1 := IsLocalization.map_radical pz.asIdeal.primeCompl (X.presheaf.stalk z) (pc.asIdeal ⊔ Ideal.span {e})
      rw [hrad.radical, Ideal.map_sup, Ideal.map_span, Set.image_singleton] at h1
      exact Ideal.radical_eq_iff.1 h1.symm
    have hπP := mem_of_isRadical_sup_span (pc.asIdeal.map (algebraMap Γ(X, W.1) (X.presheaf.stalk z))) a π u hu n hn2
      hau hπmax hradR
    have haP : a ∈ pc.asIdeal.map (algebraMap Γ(X, W.1) (X.presheaf.stalk z)) := by
      rw [hau]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hπP n (by omega))
    have := IsLocalization.comap_map_of_isPrime_disjoint pz.asIdeal.primeCompl (X.presheaf.stalk z) pc.2
      hdisjc
    apply hepc
    rw [← this]
    exact haP
  subst hn
  refine exists_mul_mem_of_map_le (S := X.presheaf.stalk z) pz.asIdeal pξ.asIdeal hpq e ?_
  rw [Ideal.map_span, Set.image_singleton, ← hadef, ← hπspan, hau, pow_one]
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  rw [Ideal.span_singleton_le_span_singleton]
  exact ⟨v, by calc π = (v * u) * π := by rw [hv, one_mul]
    _ = u * π * v := by ring⟩

/-- **Local equality.** If `I` is generated by `e` on the affine open `W`, `ξ` is the generic point of
its support, and `(e)` agrees with the prime of `ξ` after inverting an element outside the prime,
then `I` and the reduced closure of `ξ` agree on `W`. -/
theorem ideal_eq_of_exists_mul_mem [IsNormal X] (I : X.IdealSheafData) (W : X.affineOpens)
    (e : Γ(X, W.1)) (hIe : I.ideal W = Ideal.span {e}) (he0 : e ≠ 0) (ξ : X) (hξW : ξ ∈ W.1)
    (hξS : ξ ∈ I.support) (hS : ∀ y ∈ I.support, ξ ⤳ y)
    (H : ∀ x ∈ (W.2.primeIdealOf ⟨ξ, hξW⟩).asIdeal, ∃ s ∉ (W.2.primeIdealOf ⟨ξ, hξW⟩).asIdeal,
      s * x ∈ Ideal.span {e}) :
    I.ideal W = (Stacks.Chow.integralComponentAt ξ).ideal W := by
  classical
  haveI : Nonempty W.1 := ⟨⟨ξ, hξW⟩⟩
  haveI : IsDomain Γ(X, W.1) := IsIntegral.component_integral _
  haveI : IsNoetherianRing Γ(X, W.1) := IsLocallyNoetherian.component_noetherian W
  haveI : IsIntegrallyClosed Γ(X, W.1) :=
    (isNormal_iff_forall_affineOpen_normal X).mp inferInstance W inferInstance
  have hWa := W.2
  set pξ := hWa.primeIdealOf ⟨ξ, hξW⟩ with hpξ
  have hJ : (Stacks.Chow.integralComponentAt ξ).ideal W = pξ.asIdeal :=
    Stacks.Divisors.ideal_vanishingIdeal_closure_singleton ξ W hWa hξW
  have hep : e ∈ pξ.asIdeal := by
    have := (mem_support_iff_le_primeIdealOf I hξW).1 hξS
    rw [hIe] at this
    exact this (Ideal.mem_span_singleton_self e)
  have hmin : ∀ q : Ideal Γ(X, W.1), q.IsPrime → e ∈ q → pξ.asIdeal ≤ q := by
    intro q hq heq
    obtain ⟨y, hy, hyq⟩ := exists_point_primeIdealOf hWa ⟨q, hq⟩
    have hyq' : (hWa.primeIdealOf ⟨y, hy⟩).asIdeal = q := by rw [hyq]
    have hyS : y ∈ I.support := (mem_support_iff_le_primeIdealOf I hy).2
      (by rw [hIe, Ideal.span_singleton_le_iff_mem, hyq']; exact heq)
    rw [← hyq']
    exact (specializes_iff_primeIdealOf_le hWa ⟨ξ, hξW⟩ ⟨y, hy⟩).1 (hS y hyS)
  rw [hJ, hIe]
  refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 hep) ?_
  haveI := pξ.2
  exact prime_le_span_of_exists_mul_mem e he0 pξ.asIdeal hep hmin H

/-- The generic point of an irreducible support of a locally principal ideal sheaf that does not
contain `c` has coheight one. -/
theorem exists_generic_coheight_one [IsIntegral X] (I : X.IdealSheafData)
    (hI : Stacks.Divisors.IsLocallyPrincipal I) (hirr : IsIrreducible (I.support : Set X))
    (c : X) (hcS : c ∉ (I.support : Set X)) :
    ∃ ξ : X, ξ ∈ I.support ∧ (∀ y ∈ I.support, ξ ⤳ y) ∧ coheight ξ = 1 := by
  set ξ := hirr.genericPoint with hξdef
  have hcl : closure ({ξ} : Set X) = I.support := hirr.closure_genericPoint I.support.isClosed
  have hξS : ξ ∈ (I.support : Set X) := by
    rw [← hcl]; exact subset_closure rfl
  have hS : ∀ y ∈ I.support, ξ ⤳ y := fun y hy => specializes_iff_mem_closure.2 (hcl ▸ hy)
  refine ⟨ξ, hξS, hS, ?_⟩
  obtain ⟨y, hyS, hyξ, hy1⟩ := exists_specializes_coheight_le_one_of_isLocallyPrincipal I hI hξS
  have hyeq : y = ξ := (hyξ.antisymm (hS y hyS)).eq
  rw [hyeq] at hy1
  refine le_antisymm hy1 (ENat.one_le_iff_ne_zero.2 fun h0 => ?_)
  have hmax : IsMax ξ := coheight_eq_zero.1 h0
  have hle : ξ ≤ genericPoint X := Scheme.le_iff_specializes.mpr (genericPoint_specializes ξ)
  have hle' := Scheme.le_iff_specializes.mp (hmax hle)
  have hη : genericPoint X ∈ (I.support : Set X) := hcl ▸ specializes_iff_mem_closure.1 hle'
  apply hcS
  have : closure ({genericPoint X} : Set X) ⊆ I.support :=
    I.support.isClosed.closure_subset_iff.2 (by simpa using hη)
  exact this (by rw [genericPoint_closure]; trivial)

/-- A generator of an ideal sheaf on a nonempty affine open is nonzero if the support is a proper
closed subset. -/
theorem ne_zero_of_notMem_support [IsIntegral X] (I : X.IdealSheafData) (W : X.affineOpens)
    (e : Γ(X, W.1)) (hIe : I.ideal W = Ideal.span {e}) (hW : Nonempty W.1) (c : X)
    (hcS : c ∉ (I.support : Set X)) : e ≠ 0 := by
  intro he
  have hηW : genericPoint X ∈ W.1 := by
    obtain ⟨w⟩ := hW
    exact ((genericPoint_spec X).mem_open_set_iff (U := (W.1 : Set X)) W.1.isOpen).2
      ⟨w.1, trivial, w.2⟩
  have hη : genericPoint X ∈ I.support := by
    rw [mem_support_iff_le_primeIdealOf I hηW, hIe, he]
    simp
  apply hcS
  have : closure ({genericPoint X} : Set X) ⊆ I.support :=
    I.support.isClosed.closure_subset_iff.2 (by simpa using hη)
  exact this (by rw [genericPoint_closure]; trivial)

/-- **(GC), general form.** A locally principal ideal sheaf with irreducible support which is
reduced along a curve `closure{c}` not in the support, at a regular point `z` of the support in
the curve, is the reduced ideal sheaf of a prime divisor. -/
theorem exists_eq_integralComponentAt [IsNormal X] (I : X.IdealSheafData)
    (hI : Stacks.Divisors.IsLocallyPrincipal I) (hirr : IsIrreducible (I.support : Set X))
    (c : X) (hcS : c ∉ (I.support : Set X)) (z : X) (hzc : z ∈ closure ({c} : Set X))
    (hzS : z ∈ (I.support : Set X)) (hzreg : IsRegularLocalRing (X.presheaf.stalk z))
    (hred : IsReduced (Limits.pullback (Stacks.Chow.integralComponentAt c).subschemeι
      I.subschemeι)) :
    ∃ ξ : X, coheight ξ = 1 ∧ I = Stacks.Chow.integralComponentAt ξ := by
  classical
  obtain ⟨ξ, hξS, hS, hξ1⟩ := exists_generic_coheight_one I hI hirr c hcS
  refine ⟨ξ, hξ1, ?_⟩
  set J := Stacks.Chow.integralComponentAt ξ with hJdef
  have hJsupp : (J.support : Set X) = I.support := by
    rw [Stacks.Chow.coe_support_integralComponentAt]
    refine le_antisymm (I.support.isClosed.closure_subset_iff.2 (by simpa using hξS)) ?_
    exact fun y hy => specializes_iff_mem_closure.1 (hS y hy)
  -- the local computation at the regular point `z`
  have hξz : ξ ⤳ z := hS z hzS
  have hcz : c ⤳ z := specializes_iff_mem_closure.2 hzc
  obtain ⟨Wz, hzWz, ez, hez⟩ := hI z
  have hξWz : ξ ∈ Wz.1 := hξz.mem_open Wz.1.isOpen hzWz
  have hcWz : c ∈ Wz.1 := hcz.mem_open Wz.1.isOpen hzWz
  have hrad : ((Stacks.Chow.integralComponentAt c).ideal Wz ⊔ I.ideal Wz).IsRadical := by
    rw [sup_comm]
    exact isRadical_sup_of_isReduced_pullback _ I Wz hred
  have hHz := exists_mul_mem_of_regular I Wz ez hez ξ c z hξWz hcWz hzWz hξS hS hcS hξz hcz hξ1
    hzreg hrad
  have hIJz : I.ideal Wz = J.ideal Wz :=
    ideal_eq_of_exists_mul_mem I Wz ez hez
      (ne_zero_of_notMem_support I Wz ez hez ⟨⟨z, hzWz⟩⟩ c hcS) ξ hξWz hξS hS hHz
  have hstalkξ : IdealSheafData.stalk I ξ = IdealSheafData.stalk J ξ := by
    rw [IdealSheafData.stalk_eq_map_germ I ξ Wz hξWz, IdealSheafData.stalk_eq_map_germ J ξ Wz hξWz,
      hIJz]
  refine IdealSheafData.eq_of_stalk_eq I J fun w => ?_
  by_cases hw : w ∈ (I.support : Set X)
  · obtain ⟨W, hwW, e, he⟩ := hI w
    have hξW : ξ ∈ W.1 := (hS w hw).mem_open W.1.isOpen hwW
    have hJW : J.ideal W = (W.2.primeIdealOf ⟨ξ, hξW⟩).asIdeal :=
      Stacks.Divisors.ideal_vanishingIdeal_closure_singleton ξ W W.2 hξW
    have hH : ∀ x ∈ (W.2.primeIdealOf ⟨ξ, hξW⟩).asIdeal,
        ∃ s ∉ (W.2.primeIdealOf ⟨ξ, hξW⟩).asIdeal, s * x ∈ Ideal.span {e} := by
      letI : Algebra Γ(X, W.1) (X.presheaf.stalk ξ) := X.presheaf.algebra_section_stalk ⟨ξ, hξW⟩
      haveI : IsLocalization.AtPrime (X.presheaf.stalk ξ)
          (W.2.primeIdealOf ⟨ξ, hξW⟩).asIdeal := W.2.isLocalization_stalk ⟨ξ, hξW⟩
      haveI : (W.2.primeIdealOf ⟨ξ, hξW⟩).asIdeal.IsPrime := (W.2.primeIdealOf ⟨ξ, hξW⟩).2
      refine exists_mul_mem_of_map_le (S := X.presheaf.stalk ξ)
        (W.2.primeIdealOf ⟨ξ, hξW⟩).asIdeal _ le_rfl e ?_
      have h1 := IdealSheafData.stalk_eq_map_germ J ξ W hξW
      have h2 := IdealSheafData.stalk_eq_map_germ I ξ W hξW
      rw [hJW] at h1
      rw [he] at h2
      rw [← hstalkξ] at h1
      exact (h1.symm.trans h2).le
    have hIJ : I.ideal W = J.ideal W :=
      ideal_eq_of_exists_mul_mem I W e he
        (ne_zero_of_notMem_support I W e he ⟨⟨w, hwW⟩⟩ c hcS) ξ hξW hξS hS hH
    rw [IdealSheafData.stalk_eq_map_germ I w W hwW, IdealSheafData.stalk_eq_map_germ J w W hwW,
      hIJ]
  · rw [IdealSheafData.stalk_eq_top_of_notMem_support I hw,
      IdealSheafData.stalk_eq_top_of_notMem_support J (by rw [← hJsupp] at hw; exact hw)]

end Scheme

end PrimeZero

open PrimeZero

attribute [local instance] isInvertible_sheafObj_of_presheaf

/-- **(GC)** An effective Cartier divisor with irreducible support on a normal surface whose
intersection with a curve `closure{c}` is reduced at a regular point `z` is a prime divisor:
`Z(t') = G` with multiplicity one (the book's multiplicity-one step; `O_{X,z}` is a UFD, the local
equation is `u π^e`, and `O_{C,z}/(π^e)` reduced with `π|_C ≠ 0` forces `e = 1`). -/
theorem exists_prime_zeroScheme (hX : NPVar X k f)
    (hdim : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (M : ℕ)
    (t' : Γ(Nt L M, ⊤)) (hirr : IsIrreducible (zl L M t')) (c : X) (hc : height c = 1)
    (hcz : c ∉ zl L M t') (z : X) (hz : z ∈ closure {c} ∩ zl L M t') (hzreg : IsRegPt z)
    (hred : IsReduced (Limits.pullback (Stacks.Chow.integralComponentAt c).subschemeι
        (Stacks.Chow.zeroSchemeOfSection X (Nt L M) t').subschemeι)) :
    ∃ G : CodimOne X, Stacks.Chow.zeroSchemeOfSection X (Nt L M) t' =
      Stacks.Chow.integralComponentAt G.1 := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  obtain ⟨ξ, hξ1, hξ⟩ := exists_eq_integralComponentAt
    (Stacks.Chow.zeroSchemeOfSection X (Nt L M) t')
    (isLocallyPrincipal_zeroScheme X (Nt L M) t') hirr c hcz z hz.1 hz.2 hzreg hred
  exact ⟨⟨ξ, hξ1⟩, hξ⟩

end KLOS.GProofs

end
