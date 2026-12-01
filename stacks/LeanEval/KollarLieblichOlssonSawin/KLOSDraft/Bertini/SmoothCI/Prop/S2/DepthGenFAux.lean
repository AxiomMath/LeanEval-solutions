module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.DepthGenDefs
public import StacksFrontier.RingTheory.Depth.FlatLocalHom
public import StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness
public import StacksFrontier.RingTheory.RegularLocalRing.Basic

set_option maxSynthPendingDepth 3

/-!
# Auxiliary algebra for leaf F (`DepthGenF.lean`)

* depth of a flat local ring `S` over `R` is at least that of `R`;
* the localisation of a polynomial ring at a prime `q` has depth `≥ ht q` (regular ⇒ Cohen–Macaulay);
* the dimension of the localisation of an integral extension at `P` is at most `ht (P ∩ E)`.
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.Bertini.SmoothCI.S2.DepthGenF

open IsLocalRing

/-- Depth does not drop along a flat local homomorphism. -/
theorem depth_le_of_flat_local (R S : Type*) [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Module.Flat R S] :
    Module.depth R (maximalIdeal R) R ≤ Module.depth S (maximalIdeal S) S := by
  rw [Module.depth_self_eq_depth_self_add_depth_quotient_map_maximalIdeal R S]
  exact le_self_add

/-- The localisation of a polynomial ring over a field at a prime `q` has depth `≥ ht q`. -/
theorem height_le_depth_localization_mvPolynomial {k ι : Type*} [Field k] [Finite ι]
    (q : Ideal (MvPolynomial ι k)) [q.IsPrime] :
    (q.height : WithBot ℕ∞) ≤
      (Module.depth (Localization.AtPrime q) (maximalIdeal (Localization.AtPrime q))
        (Localization.AtPrime q) : ℕ∞) := by
  haveI : IsRegularLocalRing (Localization.AtPrime q) := inferInstance
  have h := (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
    (Localization.AtPrime q)).2
  unfold Module.IsMaximalCohenMacaulay at h
  rw [h, IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q)]

/-- Dimension of the local ring of an integral extension at `P` is at most `ht (P ∩ E)`. -/
theorem ringKrullDim_localization_le_height_under {E A : Type*} [CommRing E] [CommRing A]
    [Algebra E A] [Algebra.IsIntegral E A] (P : Ideal A) [P.IsPrime] :
    ringKrullDim (Localization.AtPrime P) ≤ ((P.under E).height : WithBot ℕ∞) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)]
  haveI : (P.under E).IsPrime := Ideal.IsPrime.under E P
  norm_cast
  let f : PrimeSpectrum A → PrimeSpectrum E := PrimeSpectrum.comap (algebraMap E A)
  have hf : StrictMono f := by
    intro p q hpq
    have : p.asIdeal < q.asIdeal := hpq
    exact Ideal.IsIntegral.comap_lt_comap (R := E) this
  have := Order.height_le_height_apply_of_strictMono f hf ⟨P, inferInstance⟩
  rw [← PrimeSpectrum.height_eq_orderHeight (⟨P, inferInstance⟩ : PrimeSpectrum A),
    ← PrimeSpectrum.height_eq_orderHeight (f ⟨P, inferInstance⟩)] at this
  exact this


/-- Key step: if `B_Q` is flat over `E`, `A = B/ζ` is integral over `E`, and the local rings of `E`
at primes `𝔮` have depth `≥ ht 𝔮`, then `dim (B/ζ)_Q ≤ depth B_Q`. -/
theorem ringKrullDim_locQuot_le_depthAt {E B : Type*} [CommRing E] [CommRing B] [Algebra E B]
    [IsNoetherianRing B] (ζ : Ideal B) [ζ.IsPrime] [Algebra.IsIntegral E (B ⧸ ζ)]
    (Q : Ideal B) [Q.IsPrime] (hζ : ζ ≤ Q) [Module.Flat E (Localization.AtPrime Q)]
    (hE : ∀ (q : Ideal E) [q.IsPrime], (q.height : WithBot ℕ∞) ≤
      (Module.depth (Localization.AtPrime q) (maximalIdeal (Localization.AtPrime q))
        (Localization.AtPrime q) : ℕ∞)) :
    ringKrullDim (locQuot ζ Q hζ) ≤ depthAt B Q := by
  haveI : (Q.under E).IsPrime := Ideal.IsPrime.under E Q
  have h1 : ringKrullDim (locQuot ζ Q hζ) ≤ ((Q.under E).height : WithBot ℕ∞) := by
    haveI := Ideal.isPrime_map_quotientMk_of_isPrime hζ
    have := ringKrullDim_localization_le_height_under (E := E) (A := B ⧸ ζ)
      (Q.map (Ideal.Quotient.mk ζ))
    have hu : (Q.map (Ideal.Quotient.mk ζ)).under E = Q.under E := by
      show Ideal.comap (algebraMap E (B ⧸ ζ)) _ = Ideal.comap (algebraMap E B) _
      rw [IsScalarTower.algebraMap_eq E B (B ⧸ ζ), ← Ideal.comap_comap]
      congr 1
      change Ideal.comap (Ideal.Quotient.mk ζ) (Ideal.map (Ideal.Quotient.mk ζ) Q) = Q
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker]
      exact sup_eq_left.2 hζ
    rwa [hu] at this
  refine h1.trans ((hE _).trans ?_)
  letI := Localization.AtPrime.algebraOfLiesOver (Q.under E) Q
  haveI : IsLocalHom (algebraMap (Localization.AtPrime (Q.under E)) (Localization.AtPrime Q)) :=
    Localization.isLocalHom_localRingHom _ _ _ Ideal.LiesOver.over
  haveI : Module.Flat (Localization.AtPrime (Q.under E)) (Localization.AtPrime Q) :=
    (Module.flat_iff_of_isLocalization (Localization.AtPrime (Q.under E))
      (Q.under E).primeCompl (Localization.AtPrime Q)).2 inferInstance
  exact_mod_cast depth_le_of_flat_local (Localization.AtPrime (Q.under E)) (Localization.AtPrime Q)

/- Universe-general copy of `GenericFibre.flat_atPrime_of_free`. -/
/-- Flatness of `T_q` over `D` at the primes of `T` not containing `f`, given generic freeness. -/
theorem flat_atPrime_of_free' {D : Type u} {T : Type v} [CommRing D] [CommRing T] [Algebra D T] (f : D)
    (hfree : ∀ (Rf : Type u) [CommRing Rf] [Algebra D Rf] [IsLocalization.Away f Rf]
      (Mf : Type v) [AddCommGroup Mf] [Module D Mf] [Module Rf Mf] [IsScalarTower D Rf Mf]
      (g : T →ₗ[D] Mf) [IsLocalizedModule (Submonoid.powers f) g], Module.Free Rf Mf)
    (q : PrimeSpectrum T) (hq : algebraMap D T f ∉ q.asIdeal) :
    Module.Flat D (Localization.AtPrime q.asIdeal) := by
  classical
  let Rf := Localization (Submonoid.powers f)
  let Tf := Localization (Algebra.algebraMapSubmonoid T (Submonoid.powers f))
  letI : Algebra Rf Tf := localizationAlgebra (Submonoid.powers f) T
  haveI : IsScalarTower D Rf Tf := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra, localizationAlgebra, IsLocalization.map_eq]
    exact IsScalarTower.algebraMap_apply D T Tf x
  haveI : IsLocalizedModule (Submonoid.powers f) (IsScalarTower.toAlgHom D T Tf).toLinearMap :=
    (isLocalizedModule_iff_isLocalization (S := Submonoid.powers f) (A := T) (Aₛ := Tf)).mpr
      inferInstance
  have hfr := hfree Rf Tf (IsScalarTower.toAlgHom D T Tf).toLinearMap
  have h1 : Module.Flat D Tf := by
    haveI : Module.Flat Rf Tf := Module.Flat.of_free
    haveI : Module.Flat D Rf := IsLocalization.flat Rf (Submonoid.powers f)
    exact Module.Flat.trans D Rf Tf
  set M := Algebra.algebraMapSubmonoid T (Submonoid.powers f) with hM
  have hdisj : Disjoint (q.asIdeal : Set T) (M : Set T) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y, ⟨n, rfl⟩, rfl⟩
    exact hq (q.isPrime.mem_of_pow_mem n (by simpa using hx))
  haveI hQ : (Ideal.map (algebraMap T Tf) q.asIdeal).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M Tf q.asIdeal q.isPrime hdisj.symm
  have hc := IsLocalization.comap_map_of_isPrime_disjoint M Tf q.isPrime hdisj.symm
  let Q : Ideal Tf := Ideal.map (algebraMap T Tf) q.asIdeal
  let SQ := Localization.AtPrime Q
  haveI : Module.Flat Tf SQ := IsLocalization.flat SQ Q.primeCompl
  haveI : Module.Flat D SQ := Module.Flat.trans D Tf SQ
  haveI : IsLocalization.AtPrime SQ (Q.comap (algebraMap T Tf)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M SQ Q
  have hcq : Q.comap (algebraMap T Tf) = q.asIdeal := hc
  let e : Localization.AtPrime q.asIdeal ≃ₐ[T] SQ := by
    have : IsLocalization.AtPrime SQ q.asIdeal := by
      have key : ∀ (p : Ideal T) (hp : p.IsPrime), p = q.asIdeal →
          IsLocalization.AtPrime SQ p → IsLocalization.AtPrime SQ q.asIdeal := by
        rintro p hp rfl h; exact h
      exact key _ inferInstance hcq inferInstance
    exact IsLocalization.algEquiv q.asIdeal.primeCompl _ _
  exact Module.Flat.of_linearEquiv (e.toLinearEquiv.restrictScalars D)


end KLOS.Bertini.SmoothCI.S2.DepthGenF

end
