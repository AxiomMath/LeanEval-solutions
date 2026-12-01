module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_Fib
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.PiecesDefs
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.IntegralDivisorPicardGeneration
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassBijective
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassInjective
public import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClassPullback
public import StacksFrontier.AlgebraicGeometry.Properties.Regular

set_option maxSynthPendingDepth 3

/-!
# L5, part (4): a line bundle trivial over a nonempty open of the base is a pullback

`pic_eq_pullback_of_trivial_on_open` for a `RegularFibration p : Y ⟶ S`.

Proof (the argument of Stacks 0C5G, `IntegralDivisorPicardGeneration.lean`, with one integral
divisor replaced by finitely many): `Y` is integral, Noetherian and normal, so
`c₁ : Pic Y → Cl Y` is injective (0BE8).  A trivialisation of `N` on `V = p⁻¹ W` gives a regular
meromorphic section `σ` of `N` whose divisor has no prime divisor meeting `V` in its support.  Every
prime divisor `Z` of `Y` not meeting `V` is the integral effective Cartier divisor `p⁻¹ z` for a
prime divisor `z` of `S` (`vertical_prime_divisor`), and `z` is effective Cartier since the stalks
of the regular scheme `S` are UFDs (`stalk_ufd`).  Then `c₁(p^* 𝒪_S(z)) = c₁ 𝒪_Y(p⁻¹ z) = [Z]`
(`Stacks.Divisors.schemePullbackClass_picardClass`, `weilDivisorClassOfInvertibleSheaf_eq_toWeilDivisor`)
and `M = ∑ n_Z [𝒪_S(z_Z)]` works.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules Scheme TopologicalSpace

universe u

namespace KLOS.Neron.Spec.R2.Weil

variable {Y S : Scheme.{u}} {p : Y ⟶ S}

/-- The total space of a regular fibration is regular. -/
theorem isRegular_total (hp : RegularFibration p) : IsRegular Y := by
  haveI := hp.smooth
  haveI : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have hS : ∀ U : S.affineOpens, IsRegularRing Γ(S, U) :=
    ((isRegular_tfae_cover S).out 1 2).1 hp.regular
  apply ((isRegular_tfae_cover Y).out 1 4).2
  refine ⟨S.affineOpens, fun U => p ⁻¹ᵁ U.1, ?_, ?_⟩
  · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top]
    simp
  · intro U
    haveI := hS U
    have hU : IsAffineOpen U.1 := U.2
    exact isRegular_of_smooth_over_regular (p ∣_ U.1 ≫ hU.isoSpec.hom)

/-- **A trivialising neighbourhood of the generic point**: every nonempty open of the total space
meets the fibre over the generic point of the base. -/
theorem exists_mem_fibre_generic [AlgebraicGeometry.IsIntegral S] (hp : RegularFibration p) (U : Y.Opens) (hU : (U : Set Y).Nonempty) :
    ∃ y ∈ U, p y = genericPoint S := by
  haveI : IrreducibleSpace S := inferInstance
  haveI := hp.smooth
  haveI : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨y, hy⟩ := hU
  have hopen : IsOpen (p.base '' (U : Set Y)) := p.isOpenMap _ U.isOpen
  have hmem : genericPoint S ∈ p.base '' (U : Set Y) :=
    ((genericPoint_spec S).mem_open_set_iff hopen).2 ⟨p y, trivial, y, hy, rfl⟩
  obtain ⟨y', hy', h'⟩ := hmem
  exact ⟨y', hy', h'⟩

/-- The total space of a regular fibration is an integral, Noetherian, normal, compact scheme.
Regular: `isRegular_total`; hence normal and locally Noetherian.  Compact: `p` is quasi-compact over
the compact `S`.  Integral: `Y` is connected (a clopen subset meets the integral, hence connected,
fibre over the generic point or is empty, since the open map `p` makes every nonempty open of `Y`
meet that fibre), and a connected normal locally Noetherian scheme is integral. -/
theorem total_space (hp : RegularFibration p) :
    IsIntegral Y ∧ IsLocallyNoetherian Y ∧ IsNormal Y ∧ CompactSpace Y := by
  have hreg := isRegular_total hp
  haveI : IsLocallyNoetherian Y := isLocallyNoetherian_of_isRegular hreg
  haveI : IsNormal Y := isNormal_of_isRegular Y hreg
  haveI : CompactSpace Y := ⟨by
    have h := hp.quasiCompact.isCompact_preimage Set.univ isOpen_univ
      (isCompact_univ_iff.2 hp.compactSpace)
    simpa using h⟩
  haveI := hp.isIntegral
  haveI : IrreducibleSpace S := inferInstance
  set η := genericPoint S with hη
  haveI hfib : AlgebraicGeometry.IsIntegral (p.fiber η) := hp.integralFibres η
  have hsurj : ∀ y : Y, p y = η → ∃ z : p.fiber η, p.fiberι η z = y := fun y hy => by
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p)
      (g := S.fromSpecResidueField η) y (Classical.choice inferInstance)
      (by rw [hy, Scheme.fromSpecResidueField_apply])
    exact ⟨z, hz⟩
  have hzero : ∀ B : Set Y, IsOpen B → (p.fiberι η ⁻¹' B) = ∅ → B = ∅ := fun B hB h => by
    by_contra hne
    obtain ⟨y', hy', hpy⟩ := exists_mem_fibre_generic hp ⟨B, hB⟩ (Set.nonempty_iff_ne_empty.2 hne)
    obtain ⟨z, hz⟩ := hsurj y' hpy
    have : z ∈ p.fiberι η ⁻¹' B := by simpa [hz] using hy'
    rw [h] at this
    exact this
  have hnonempty : Nonempty Y := by
    obtain ⟨z⟩ := (inferInstance : Nonempty (p.fiber η))
    exact ⟨p.fiberι η z⟩
  haveI : ConnectedSpace Y := by
    haveI : PreconnectedSpace Y := by
      rw [preconnectedSpace_iff_clopen]
      intro A hA
      have hcl : IsClopen (p.fiberι η ⁻¹' A) := hA.preimage (p.fiberι η).continuous
      rcases isClopen_iff.1 hcl with h | h
      · exact Or.inl (hzero A hA.isOpen h)
      · right
        have hc : p.fiberι η ⁻¹' Aᶜ = ∅ := by
          rw [Set.preimage_compl, h, Set.compl_univ]
        have := hzero Aᶜ hA.compl.isOpen hc
        simpa using this
    exact { toNonempty := hnonempty }
  exact ⟨Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal, inferInstance, inferInstance, inferInstance⟩

/-- **(EXTERNAL)** The local rings of a regular scheme are unique factorisation domains
(Auslander–Buchsbaum). -/
theorem stalk_ufd (hp : RegularFibration p) (s : S) : UniqueFactorizationMonoid (S.presheaf.stalk s) := by
  obtain ⟨U, hsU, hreg⟩ := hp.regular s
  have hU : IsAffineOpen U.val := U.2
  haveI := (hU.primeIdealOf ⟨s, hsU⟩).isPrime
  haveI := IsRegularRing.isRegularLocalRing_localization (R := Γ(S, U.val))
    (hU.primeIdealOf ⟨s, hsU⟩).asIdeal
  letI : Algebra Γ(S, U.val) (S.presheaf.stalk s) := (S.presheaf.germ U.val s hsU).hom.toAlgebra
  haveI := hU.isLocalization_stalk ⟨s, hsU⟩
  haveI : IsRegularLocalRing (S.presheaf.stalk s) := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (hU.primeIdealOf ⟨s, hsU⟩).asIdeal.primeCompl
      (Localization.AtPrime (hU.primeIdealOf ⟨s, hsU⟩).asIdeal) (S.presheaf.stalk s)).toRingEquiv
  exact IsRegularLocalRing.uniqueFactorizationMonoid _

/-- Flat local homomorphisms of Noetherian local rings do not decrease the Krull dimension
(flat going-down: `ht P = ht p + ht (P / pS)`). -/
theorem ringKrullDim_le_of_flat_local (R A : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A]
    [IsLocalHom (algebraMap R A)] [Module.Flat R A] : ringKrullDim R ≤ ringKrullDim A := by
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (IsLocalRing.maximalIdeal R)
    (IsLocalRing.maximalIdeal A)
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast (h ▸ le_self_add)

/-- If a flat local homomorphism of Noetherian local rings preserves the Krull dimension and
the closed fibre is a domain, then `m_R A = m_A`. -/
theorem extendedMaximalIdeal_eq_of_dim_eq (R A : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A]
    [IsLocalHom (algebraMap R A)] [Module.Flat R A]
    (h : ringKrullDim A = ringKrullDim R)
    (hdom : IsDomain (A ⧸ Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R))) :
    Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal A := by
  set I := Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R) with hI
  have h1 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (IsLocalRing.maximalIdeal R)
    (IsLocalRing.maximalIdeal A)
  have hle : I ≤ IsLocalRing.maximalIdeal A := by
    rw [hI, Ideal.map_le_iff_le_comap]
    intro x hx
    exact (IsLocalRing.mem_maximalIdeal _).2 (fun hu => (IsLocalRing.mem_maximalIdeal _).1 hx
      ((isUnit_map_iff (algebraMap R A) x).1 hu))
  have hfin : (IsLocalRing.maximalIdeal R).height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
  have hAR : (IsLocalRing.maximalIdeal A).height = (IsLocalRing.maximalIdeal R).height := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at h
    exact_mod_cast h
  have ht0 : (Ideal.map (Ideal.Quotient.mk I) (IsLocalRing.maximalIdeal A)).height = 0 := by
    rw [hAR] at h1
    have : (IsLocalRing.maximalIdeal R).height + 0 = (IsLocalRing.maximalIdeal R).height +
        (Ideal.map (Ideal.Quotient.mk (Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R)))
          (IsLocalRing.maximalIdeal A)).height := by rw [add_zero]; exact h1
    exact (WithTop.add_left_cancel hfin this).symm
  haveI : (Ideal.map (Ideal.Quotient.mk I) (IsLocalRing.maximalIdeal A)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa [Ideal.mk_ker] using hle)
  have hbot := Ideal.height_eq_zero_iff_eq_bot.mp ht0
  rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at hbot
  exact le_antisymm hle hbot

/-- Along a flat morphism the codimension of the image of a point is at most that of the point. -/
theorem coheight_le_of_flat {Y S : Scheme.{u}} (p : Y ⟶ S) [Flat p] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian S] (y : Y) : Order.coheight (p y) ≤ Order.coheight y := by
  have key : ringKrullDim (S.presheaf.stalk (p y)) ≤ ringKrullDim (Y.presheaf.stalk y) := by
    let _ : Algebra (S.presheaf.stalk (p y)) (Y.presheaf.stalk y) := (p.stalkMap y).hom.toAlgebra
    haveI : IsLocalHom (algebraMap (S.presheaf.stalk (p y)) (Y.presheaf.stalk y)) :=
      inferInstanceAs (IsLocalHom (p.stalkMap y).hom)
    haveI : Module.Flat (S.presheaf.stalk (p y)) (Y.presheaf.stalk y) := Flat.stalkMap p y
    exact ringKrullDim_le_of_flat_local _ _
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at key
  exact_mod_cast key

/-- Scheme-level form: if `y` has the same codimension as `p y` and the fibre through `y` is
integral, then the extended maximal ideal of `O_{S,py}` is the maximal ideal of `O_{Y,y}`. -/
theorem extendedMaximalIdeal_eq_of_fibre {Y S : Scheme.{u}} (p : Y ⟶ S) [Flat p]
    [IsLocallyNoetherian Y] [IsLocallyNoetherian S] (y : Y)
    (hdim : Order.coheight y = Order.coheight (p y))
    (hF : AlgebraicGeometry.IsIntegral (p.fiber (p y))) :
    Ideal.map (p.stalkMap y).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk (p y))) =
      IsLocalRing.maximalIdeal (Y.presheaf.stalk y) := by
  let _ : Algebra (S.presheaf.stalk (p y)) (Y.presheaf.stalk y) := (p.stalkMap y).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (S.presheaf.stalk (p y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (p.stalkMap y).hom)
  haveI : Module.Flat (S.presheaf.stalk (p y)) (Y.presheaf.stalk y) := Flat.stalkMap p y
  haveI : IsDomain ((p.fiber (p y)).presheaf.stalk (p.asFiber y)) := inferInstance
  have hdom : IsDomain ((Y.presheaf.stalk y) ⧸
      Ideal.map (p.stalkMap y).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk (p y)))) :=
    (quotientStalkEquivFiberStalk p y).toMulEquiv.isDomain
  refine extendedMaximalIdeal_eq_of_dim_eq (S.presheaf.stalk (p y)) (Y.presheaf.stalk y) ?_ hdom
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, hdim]

/-- A point `y` of `Y` of the same codimension as its image `s = p y`, whose fibre `p⁻¹ s` is
integral, is (the image of) the generic point of that fibre. -/
theorem exists_eq_genericPoint_fibre {Y S : Scheme.{u}} (p : Y ⟶ S) [Flat p]
    [IsLocallyNoetherian Y] [IsLocallyNoetherian S] (s : S)
    (hF : AlgebraicGeometry.IsIntegral (p.fiber s)) (y : Y) (hy : p y = s)
    (hdim : Order.coheight y = Order.coheight s) :
    p.fiberι s (genericPoint (p.fiber s)) = y := by
  subst hy
  have hI := extendedMaximalIdeal_eq_of_fibre p y hdim hF
  have hfield : IsField ((p.fiber (p y)).presheaf.stalk (p.asFiber y)) := by
    have hQ : IsField ((Y.presheaf.stalk y) ⧸
        Ideal.map (p.stalkMap y).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk (p y)))) := by
      rw [hI]
      exact Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.1 inferInstance
    exact MulEquiv.isField hQ (quotientStalkEquivFiberStalk p y).toMulEquiv.symm
  have hdim0 : ringKrullDim ((p.fiber (p y)).presheaf.stalk (p.asFiber y)) = 0 :=
    ringKrullDim_eq_zero_of_isField hfield
  rw [ringKrullDim_stalk_eq_coheight] at hdim0
  have hc : Order.coheight (p.asFiber y) = 0 := by exact_mod_cast hdim0
  have hmax : IsMax (p.asFiber y) := Order.coheight_eq_zero.mp hc
  have hxη : p.asFiber y = genericPoint (p.fiber (p y)) := by
    have h1 : p.asFiber y ≤ genericPoint (p.fiber (p y)) := by
      rw [Scheme.le_iff_specializes]; exact genericPoint_specializes _
    have h2 := hmax h1
    rw [Scheme.le_iff_specializes] at h2 h1
    exact (h2.antisymm h1).eq
  rw [← hxη]
  exact p.fiberι_asFiber y

/-- A prime divisor `Z` of `Y` whose generic point `ζ` lies over a point outside the
nonempty open `W` lies over a prime divisor `z` of `S`: `p ζ` has height `1`.

Proof: `p ζ ≠ η` (else `ζ ∈ p⁻¹ W`), so `ht(p ζ) ≥ 1`; and `ht(p ζ) ≤ ht(ζ) = 1` since
`O_{S,pζ} → O_{Y,ζ}` is a flat local homomorphism (flat going down). -/
theorem vertical_point_height_one (hp : RegularFibration p) [IsIntegral Y]
    [IsLocallyNoetherian Y] (W : S.Opens) (hW : W ≠ ⊥) (Z : PrimeDivisor Y)
    (hZ : p Z.genericPoint ∉ W) :
    ∃ z : PrimeDivisor S, p Z.genericPoint = z.genericPoint := by
  haveI := hp.isIntegral
  haveI := hp.isLocallyNoetherian
  haveI : IrreducibleSpace S := inferInstance
  haveI := hp.smooth
  haveI : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have hne : p Z.genericPoint ≠ genericPoint S := fun h => by
    apply hZ
    rw [h]
    have hWn : (W : Set S).Nonempty := (Opens.ne_bot_iff_nonempty W).mp hW
    obtain ⟨w, hw⟩ := hWn
    exact ((genericPoint_spec S).mem_open_set_iff W.isOpen).2 ⟨w, trivial, hw⟩
  have hlt : p Z.genericPoint < genericPoint S := by
    refine lt_of_le_not_ge ?_ ?_
    · rw [Scheme.le_iff_specializes]
      exact genericPoint_specializes _
    · intro h
      rw [Scheme.le_iff_specializes] at h
      exact hne ((genericPoint_specializes _).antisymm h).symm.eq
  have h1 : (1 : ℕ∞) ≤ Order.coheight (p Z.genericPoint) := by
    have := Order.coheight_add_one_le hlt
    calc (1 : ℕ∞) ≤ Order.coheight (genericPoint S) + 1 := le_add_self
      _ ≤ _ := this
  have h2 := coheight_le_of_flat p Z.genericPoint
  rw [PrimeDivisor.coheight_genericPoint] at h2
  have h3 : Order.coheight (p Z.genericPoint) = 1 := le_antisymm h2 h1
  exact ⟨PrimeDivisor.ofCoheightOne _ h3, (PrimeDivisor.genericPoint_ofCoheightOne _ h3).symm⟩

/-- **(EXTERNAL, the geometric heart)** Let `z` be a prime divisor of `S` whose ideal sheaf is an
effective Cartier divisor, and `Z` a prime divisor of `Y` over `z`.  Then the pullback `p⁻¹ z` is
an effective Cartier divisor whose Weil divisor is exactly `[Z]`.

Proof: let `s` be the generic point of `z`, `O_{S,s}` is a DVR (regular of dimension one) with
uniformizer `π` generating the stalk of `z.idealSheaf`.  A prime divisor `Z'` of `Y` in the support
`p⁻¹ z` has `p ζ'` a point of `closure{s}` of height `≤ ht ζ' = 1` (flat going down), hence `= s`;
so `ζ'` lies in the integral fibre `p⁻¹ s` (`hp.integralFibres`) whose generic point `ξ` has
`1 ≤ ht ξ ≤ ht ζ' = 1`, so `ζ' = ξ = ζ`.  The multiplicity at `ζ` is
`length O_{Y,ζ}/(π) = length` of the local ring of the fibre at its generic point, a field, `= 1`
(`m_s O_{Y,ζ} = (π)`; compare `quotientStalkEquivFiberStalk`). -/
theorem weilDivisor_comap_prime (hp : RegularFibration p) [IsNoetherian Y] [IsIntegral Y]
    (z : PrimeDivisor S) (hz : Stacks.Divisors.IsEffectiveCartierDivisor z.idealSheaf)
    (hE' : Stacks.Divisors.IsEffectiveCartierDivisor (z.idealSheaf.comap p))
    (Z : PrimeDivisor Y) (hZ : p Z.genericPoint = z.genericPoint) :
    effectiveCartierWeilDivisor (z.idealSheaf.comap p) hE' = Z.toWeilDivisor := by
  classical
  haveI := hp.isIntegral
  haveI := hp.isLocallyNoetherian
  haveI : Flat p := by
    haveI := hp.smooth
    haveI : Smooth p := SmoothOfRelativeDimension.smooth 1 p
    infer_instance
  have hcs : Order.coheight z.genericPoint = 1 := PrimeDivisor.coheight_genericPoint z
  have hcζ : Order.coheight Z.genericPoint = 1 := PrimeDivisor.coheight_genericPoint Z
  have hF : ∀ s : S, AlgebraicGeometry.IsIntegral (p.fiber s) := hp.integralFibres
  refine Subtype.ext (funext fun Z' => ?_)
  by_cases hZ' : Z' = Z
  · subst hZ'
    rw [PrimeDivisor.toWeilDivisor_val_self]
    obtain ⟨f, hf, -⟩ := exists_stalk_eq_span_of_isEffectiveCartierDivisor hE' Z'.genericPoint
    rw [effectiveCartierWeilDivisor_apply_of_stalk_eq_span _ hE' Z' f hf]
    have hdim : Order.coheight Z'.genericPoint = Order.coheight (p Z'.genericPoint) := by
      rw [PrimeDivisor.coheight_genericPoint, hZ, hcs]
    have hI := extendedMaximalIdeal_eq_of_fibre p Z'.genericPoint hdim (hF _)
    have hst : IdealSheafData.stalk (z.idealSheaf.comap p) Z'.genericPoint =
        IsLocalRing.maximalIdeal (Y.presheaf.stalk Z'.genericPoint) := by
      rw [stalk_comap, ← hI]
      congr 1
      have := PrimeDivisor.stalk_idealSheaf_genericPoint z
      rw [← hZ] at this
      exact this
    have hspan : Ideal.span {f} = IsLocalRing.maximalIdeal (Y.presheaf.stalk Z'.genericPoint) :=
      hf.symm.trans hst
    rw [hspan]
    have hsimple : IsSimpleModule (Y.presheaf.stalk Z'.genericPoint)
        ((Y.presheaf.stalk Z'.genericPoint) ⧸
          IsLocalRing.maximalIdeal (Y.presheaf.stalk Z'.genericPoint)) :=
      isSimpleModule_iff_quot_maximal.2 ⟨_, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩
    rw [Module.length_eq_one_iff.2 hsimple]
    rfl
  · rw [PrimeDivisor.toWeilDivisor_val_of_ne hZ']
    by_cases hmem : Z'.genericPoint ∈ (z.idealSheaf.comap p).support
    · exfalso
      apply hZ'
      -- the image of `ζ'` lies in `closure{s}`
      have hmem' : p Z'.genericPoint ∈ (z.idealSheaf.support : Set S) := by
        rw [Scheme.IdealSheafData.support_comap] at hmem
        exact hmem
      have hspec : z.genericPoint ⤳ p Z'.genericPoint := by
        have : p Z'.genericPoint ∈ (z.support : Set S) := hmem'
        rw [PrimeDivisor.support_eq_closure_genericPoint] at this
        exact specializes_iff_mem_closure.2 this
      have hle : Order.coheight (p Z'.genericPoint) ≤ 1 := by
        have := coheight_le_of_flat p Z'.genericPoint
        rwa [PrimeDivisor.coheight_genericPoint] at this
      have heq : p Z'.genericPoint = z.genericPoint := by
        by_contra hne
        have hlt : p Z'.genericPoint < z.genericPoint := by
          refine lt_of_le_not_ge ?_ ?_
          · rw [Scheme.le_iff_specializes]; exact hspec
          · intro h
            rw [Scheme.le_iff_specializes] at h
            exact hne (hspec.antisymm h).eq.symm
        have := Order.coheight_add_one_le hlt
        rw [hcs] at this
        have h2 : (1 : ℕ∞) + 1 ≤ Order.coheight (p Z'.genericPoint) := this
        have h3 := le_trans h2 hle
        have h4 : ¬ ((1 : ℕ∞) + 1 ≤ 1) := by decide
        exact h4 h3
      have hc : Order.coheight Z.genericPoint = Order.coheight (p Z.genericPoint) := by
        rw [PrimeDivisor.coheight_genericPoint, hZ, hcs]
      have e1 := exists_eq_genericPoint_fibre p (p Z.genericPoint) (hF _) Z.genericPoint rfl hc
      have e2 := exists_eq_genericPoint_fibre p (p Z.genericPoint) (hF _) Z'.genericPoint
        (heq.trans hZ.symm) (by rw [PrimeDivisor.coheight_genericPoint, hZ, hcs])
      exact PrimeDivisor.genericPoint_injective (e2.symm.trans e1)
    · exact effectiveCartierWeilDivisor_apply_of_notMem_support _ hE' Z' hmem

/-- A prime divisor of `Y` outside `p⁻¹ W` is the Weil divisor of a pulled-back effective Cartier
divisor of `S`. -/
theorem vertical_prime_divisor (hp : RegularFibration p) [IsNoetherian Y] [IsIntegral Y]
    (W : S.Opens) (hW : W ≠ ⊥) (Z : PrimeDivisor Y) (hZ : p Z.genericPoint ∉ W) :
    ∃ (E : S.IdealSheafData) (hE : Stacks.Divisors.IsEffectiveCartierDivisor E)
      (hE' : Stacks.Divisors.IsEffectiveCartierDivisor (E.comap p)),
      effectiveCartierWeilDivisor (E.comap p) hE' = Z.toWeilDivisor := by
  haveI := hp.isIntegral
  haveI := hp.isLocallyNoetherian
  obtain ⟨z, hz⟩ := vertical_point_height_one hp W hW Z hZ
  have hzc : Stacks.Divisors.IsEffectiveCartierDivisor z.idealSheaf :=
    PrimeDivisor.isEffectiveCartierDivisor_idealSheaf (stalk_ufd hp) z
  haveI : Flat p := by
    haveI := hp.smooth
    haveI : Smooth p := SmoothOfRelativeDimension.smooth 1 p
    infer_instance
  have hE' := Stacks.Divisors.isPullbackDefined_of_flat p z.idealSheaf hzc
  exact ⟨z.idealSheaf, hzc, hE', weilDivisor_comap_prime hp z hzc hE' Z hz⟩

/-- **A trivialisation on an open gives a section generating the stalks there.** -/
theorem exists_isStalkBasis_of_pullback_eq_zero (L : Y.Modules)
    [hL : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L]
    (U : Y.Opens) (hL' : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L)
    (h : pullbackPicardHom U.ι (Y.picardClass L hL') = 0) :
    ∃ t : Γ(L, U),
      ∀ (y : Y) (hy : y ∈ U), Stacks.Divisors.IsStalkBasis L y (L.presheaf.germ U y hy t) := by
  have h' := (Stacks.SheafOfModules.pullbackPicardHom_picardClass U.ι L hL').symm.trans h
  obtain ⟨φ⟩ := (Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff U.ι L hL').1 h'
  have e0 : Stacks.SheafOfModules.IsTrivial (Scheme.Opens.toScheme U).presheaf
      (Scheme.Opens.toScheme U).ringCatIsSheaf (L.restrict U.ι) :=
    ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app L ≪≫ φ⟩
  obtain ⟨e0⟩ := e0
  let e : L.over U ≅ _root_.SheafOfModules.unit (Y.ringCatSheaf.over U) :=
    Stacks.AlgebraicGeometry.TwistMapsInvertible.overIsoUnitOfRestrictIsoUnit L U e0
  exact ⟨(Stacks.Divisors.frameSections Y L e).symm 1,
    fun y hy => Stacks.ChernCap42.isStalkBasis_germ_frameSections L e y hy⟩

/-- A nonempty open of the integral base has nonempty (hence dense) preimage, containing the
generic point of the integral total space. -/
theorem genericPoint_mem_preimage (hp : RegularFibration p) [IsIntegral Y] [Nonempty Y]
    (W : S.Opens) (hW : W ≠ ⊥) : genericPoint Y ∈ p ⁻¹ᵁ W := by
  haveI := hp.isIntegral
  haveI := hp.smooth
  haveI : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have hWn : (W : Set S).Nonempty := (Opens.ne_bot_iff_nonempty W).mp hW
  haveI : IrreducibleSpace S := inferInstance
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ : (Set.range p.base ∩ (W : Set S)).Nonempty :=
    nonempty_preirreducible_inter p.isOpenMap.isOpen_range W.isOpen
      (Set.range_nonempty _) hWn
  exact (genericPoint_spec Y).mem_open_set_iff (p ⁻¹ᵁ W).isOpen |>.2 ⟨y, trivial, hy⟩

/-- A Weil divisor on a compact scheme has finite support. -/
theorem weilDivisor_support_finite [CompactSpace Y] (D : WeilDivisor Y) :
    {Z : PrimeDivisor Y | D.1 Z ≠ 0}.Finite := by
  have hD := (mem_weilDivisor_iff D.1).1 D.2
  refine (hD.finite_nonempty_of_compact).subset ?_
  intro Z hZ
  simp only [Set.mem_setOf_eq] at hZ ⊢
  rw [if_neg hZ]
  exact ⟨Z.genericPoint, by
    show Z.genericPoint ∈ (Z.idealSheaf.support : Set Y)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨_, rfl⟩⟩

/-- The order of vanishing along a prime divisor of a local equation of an effective Cartier
divisor is the length of the quotient of the local ring by it (copied from
`StacksDraft/AlgebraicGeometry/Curves/LinearSystemScheme/WeilDivisorClass.lean`, whose import
disturbs instance resolution here). -/
theorem ord_algebraMap_eq_length_quotient' [IsLocallyNoetherian Y] [IsIntegral Y]
    (Z : PrimeDivisor Y) {c : Y.presheaf.stalk Z.genericPoint}
    (hc : c ∈ nonZeroDivisors (Y.presheaf.stalk Z.genericPoint)) :
    Y.ord (algebraMap (Y.presheaf.stalk Z.genericPoint) Y.functionField c) Z.genericPoint =
      ((Module.length (Y.presheaf.stalk Z.genericPoint)
        ((Y.presheaf.stalk Z.genericPoint) ⧸ Ideal.span {c})).toNat : ℤ) := by
  have hz : Order.coheight Z.genericPoint = 1 := PrimeDivisor.coheight_genericPoint Z
  have : Ring.KrullDimLE 1 (Y.presheaf.stalk Z.genericPoint) :=
    krullDimLE_of_coheight_le hz.le
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hc)
  have hne : algebraMap (Y.presheaf.stalk Z.genericPoint) Y.functionField c ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  rw [Scheme.ord_eq_iff hz hne]
  show Ring.ordFrac _ _ = _
  rw [Ring.ordFrac_eq_ord _ hc0, Ring.ordMonoidWithZeroHom_eq_coe _ hc hn.symm]
  have hlen : (Module.length (Y.presheaf.stalk Z.genericPoint)
      ((Y.presheaf.stalk Z.genericPoint) ⧸ Ideal.span {c})).toNat = n := by
    show (Ring.ord (Y.presheaf.stalk Z.genericPoint) c).toNat = n
    rw [← hn, ENat.toNat_natCast]
  rw [hlen]

/-- **The Weil divisor class of `𝒪_Y(D)` is the class of `[D]`** (copied, see above). -/
theorem weilDivisorClassOfInvertibleSheaf_modulesInvertibleSheaf' [IsNoetherian Y] [IsIntegral Y]
    (D : Y.IdealSheafData) [hD : Stacks.Divisors.IsEffectiveCartierDivisor D] :
    weilDivisorClassOfInvertibleSheaf Y (Stacks.Divisors.modulesInvertibleSheaf D) =
      (effectiveCartierWeilDivisor D hD : weilDivisorClassGroup Y) := by
  refine weilDivisorClassOfInvertibleSheaf_eq_of_forall_ord D _ fun Z c hc => ?_
  obtain ⟨g, hg, hgreg⟩ := exists_stalk_eq_span_of_isEffectiveCartierDivisor hD Z.genericPoint
  have hassoc : Associated c g := by
    rw [← Ideal.span_singleton_eq_span_singleton, ← hc, hg]
  have hcreg : c ∈ nonZeroDivisors (Y.presheaf.stalk Z.genericPoint) := by
    obtain ⟨u, rfl⟩ := hassoc.symm
    exact mul_mem_nonZeroDivisors.mpr ⟨hgreg, u.isUnit.mem_nonZeroDivisors⟩
  rw [effectiveCartierWeilDivisor_apply_of_stalk_eq_span D hD Z c hc,
    ord_algebraMap_eq_length_quotient' Z hcreg]

/-- The first Chern class of the pullback of `𝒪_S(E)` along a flat `p` is the class of the Weil
divisor of the pulled-back effective Cartier divisor. -/
theorem c1_pullback_vertical [IsNoetherian Y] [IsIntegral Y] [Flat p]
    (E : S.IdealSheafData) [hE : Stacks.Divisors.IsEffectiveCartierDivisor E]
    (hE' : Stacks.Divisors.IsEffectiveCartierDivisor (E.comap p)) :
    weilDivisorClassOfPicardClass Y
        (pullbackPicardHom p (S.picardClass (Stacks.Divisors.invertibleSheaf' E)
          (Stacks.Divisors.isInvertible_invertibleSheaf_picard E))) =
      ((effectiveCartierWeilDivisor (E.comap p) hE' : WeilDivisor Y) : weilDivisorClassGroup Y) := by
  haveI := Stacks.Divisors.isPullbackDefined_of_flat p E hE
  rw [Stacks.SheafOfModules.pullbackPicardHom_picardClass]
  have e : Stacks.SheafOfModules.pullbackPicardClass p (Stacks.Divisors.invertibleSheaf' E)
        (Stacks.Divisors.isInvertible_invertibleSheaf_picard E) =
      Y.picardClass (Stacks.Divisors.invertibleSheaf' (E.comap p))
        (Stacks.Divisors.isInvertible_invertibleSheaf_picard (E.comap p)) := by
    refine (Y.picardClass_eq_iff _ _ _ _).2 ⟨?_⟩
    exact Stacks.Divisors.invertibleSheafPullbackIso p E
  rw [e]
  haveI := hE'
  exact (weilDivisorClassOfPicardClass_picardClass Y
    (Stacks.Divisors.modulesInvertibleSheaf (E.comap p))).trans
    (weilDivisorClassOfInvertibleSheaf_modulesInvertibleSheaf' (E.comap p))

/-- A Weil divisor with coefficients supported in a finite set `F` is the finite sum of its
multiples of prime divisors. -/
theorem weilDivisor_eq_sum [IsIntegral Y] [IsLocallyNoetherian Y] (D : WeilDivisor Y)
    (F : Finset (PrimeDivisor Y)) (hF : ∀ Z, D.1 Z ≠ 0 → Z ∈ F) :
    D = ∑ Z ∈ F, D.1 Z • Z.toWeilDivisor := by
  classical
  refine Subtype.ext (funext fun Z' => ?_)
  rw [AddSubgroup.val_finset_sum, Finset.sum_apply]
  simp only [AddSubgroup.coe_zsmul, Pi.smul_apply, smul_eq_mul]
  by_cases hZ' : Z' ∈ F
  · rw [Finset.sum_eq_single Z']
    · rw [PrimeDivisor.toWeilDivisor_val_self, mul_one]
    · intro Z _ hZ
      rw [PrimeDivisor.toWeilDivisor_val_of_ne (Ne.symm hZ), mul_zero]
    · intro h; exact absurd hZ' h
  · have h0 : D.1 Z' = 0 := by
      by_contra h; exact hZ' (hF Z' h)
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun Z hZ => ?_
    have hne : Z' ≠ Z := fun h => hZ' (h ▸ hZ)
    rw [PrimeDivisor.toWeilDivisor_val_of_ne hne, mul_zero]

/-- **(4)** A line bundle on the total space of a regular fibration which is trivial over
`p⁻¹ W`, `W ≠ ∅` open, is a pullback from the base. -/
theorem pic_eq_pullback_of_trivial_on_open (hp : RegularFibration p) (W : S.Opens) (hW : W ≠ ⊥)
    (N : Y.picardGroup) (hN : pullbackPicardHom (Scheme.Opens.ι (p ⁻¹ᵁ W)) N = 0) :
    ∃ M : S.picardGroup, N = pullbackPicardHom p M := by
  haveI := hp.isIntegral
  haveI := hp.isLocallyNoetherian
  obtain ⟨hYi, hYn, hYnorm, hYc⟩ := total_space hp
  haveI := hYi
  haveI := hYn
  haveI := hYnorm
  haveI := hYc
  obtain ⟨L, hL, rfl⟩ : ∃ (L : Y.Modules) (hL : Stacks.SheafOfModules.IsInvertible Y.presheaf
      Y.ringCatIsSheaf L), Y.picardClass L hL = N :=
    Stacks.SheafOfModules.exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf N
  haveI hLag : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L :=
    hL.toAlgebraicGeometry _ _ _
  haveI : L.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_of_isInvertible L
  haveI : Flat p := by
    haveI := hp.smooth
    haveI : Smooth p := SmoothOfRelativeDimension.smooth 1 p
    infer_instance
  obtain ⟨t, htb⟩ := exists_isStalkBasis_of_pullback_eq_zero L (p ⁻¹ᵁ W) hL hN
  have hηV := genericPoint_mem_preimage hp W hW
  have hs := isRegularMeromorphicSection_of_isStalkBasis_genericPoint L t hηV (htb _ hηV)
  have hD0 : ∀ Z : PrimeDivisor Y, Z.genericPoint ∈ (p ⁻¹ᵁ W) →
      (weilDivisorOfMeromorphicSection Y L _ hs).val Z = 0 := fun Z hZ =>
    orderOfVanishingMeromorphic_eq_zero_of_isStalkBasis L t htb hηV hs Z hZ
  set D := weilDivisorOfMeromorphicSection Y L _ hs with hDdef
  have hfin := weilDivisor_support_finite D
  classical
  set F := hfin.toFinset with hF
  haveI : IsNoetherian Y := ⟨⟩
  have hvert : ∀ Z : PrimeDivisor Y, D.val Z ≠ 0 → ∃ (E : S.IdealSheafData)
      (hE : Stacks.Divisors.IsEffectiveCartierDivisor E)
      (hE' : Stacks.Divisors.IsEffectiveCartierDivisor (E.comap p)),
      effectiveCartierWeilDivisor (E.comap p) hE' = Z.toWeilDivisor := fun Z hZ =>
    vertical_prime_divisor hp W hW Z (fun hmem => hZ (hD0 Z hmem))
  choose E hE hE' heq using hvert
  have hcN : weilDivisorClassOfPicardClass Y (Y.picardClass L hL) =
      ((D : WeilDivisor Y) : weilDivisorClassGroup Y) :=
    (weilDivisorClassOfPicardClass_picardClass Y L).trans
      (weilDivisorClassOfInvertibleSheaf_eq Y L _ hs)
  have hmem : ∀ Z : PrimeDivisor Y, Z ∈ F → D.1 Z ≠ 0 := fun Z hZ => by
    simpa [hF] using hZ
  have hDsum : D = ∑ Z ∈ F, D.1 Z • Z.toWeilDivisor :=
    weilDivisor_eq_sum D F (fun Z hZ => by simpa [hF] using hZ)
  refine ⟨∑ Z ∈ F.attach, D.1 Z.1 • S.picardClass
    (Stacks.Divisors.invertibleSheaf' (E Z.1 (hmem Z.1 Z.2)))
    (@Stacks.Divisors.isInvertible_invertibleSheaf_picard _ (E Z.1 (hmem Z.1 Z.2))
      (hE Z.1 (hmem Z.1 Z.2))), ?_⟩
  refine picardToWeilDivisorClassGroup_injective Y ?_
  show weilDivisorClassOfPicardClass Y _ = weilDivisorClassOfPicardClass Y _
  rw [hcN]
  have hterm : ∀ (Z : PrimeDivisor Y) (hZ : Z ∈ F),
      weilDivisorClassOfPicardClass Y (pullbackPicardHom p (S.picardClass
        (Stacks.Divisors.invertibleSheaf' (E Z (hmem Z hZ)))
        (@Stacks.Divisors.isInvertible_invertibleSheaf_picard _ (E Z (hmem Z hZ))
          (hE Z (hmem Z hZ))))) = ((Z.toWeilDivisor : WeilDivisor Y) : weilDivisorClassGroup Y) := by
    intro Z hZ
    haveI := hE Z (hmem Z hZ)
    have := c1_pullback_vertical (p := p) (E Z (hmem Z hZ)) (hE' Z (hmem Z hZ))
    rw [heq Z (hmem Z hZ)] at this
    exact this
  let c1 : Y.picardGroup →+ weilDivisorClassGroup Y := picardToWeilDivisorClassGroup Y
  change _ = c1 (pullbackPicardHom p _)
  rw [map_sum (pullbackPicardHom p), map_sum c1]
  have hstep : ∀ x ∈ F.attach, c1 (pullbackPicardHom p (D.1 x.1 •
      S.picardClass (Stacks.Divisors.invertibleSheaf' (E x.1 (hmem x.1 x.2)))
        (@Stacks.Divisors.isInvertible_invertibleSheaf_picard _ (E x.1 (hmem x.1 x.2))
          (hE x.1 (hmem x.1 x.2))))) =
      D.1 x.1 • weilDivisorClassOfPicardClass Y (pullbackPicardHom p
        (S.picardClass (Stacks.Divisors.invertibleSheaf' (E x.1 (hmem x.1 x.2)))
          (@Stacks.Divisors.isInvertible_invertibleSheaf_picard _ (E x.1 (hmem x.1 x.2))
            (hE x.1 (hmem x.1 x.2))))) := fun x _ =>
    (congrArg c1 (map_zsmul (pullbackPicardHom p) _ _)).trans (map_zsmul c1 _ _)
  refine Eq.trans ?_ (Finset.sum_congr rfl hstep).symm
  have h1 : ∑ x ∈ F.attach, D.1 x.1 • weilDivisorClassOfPicardClass Y (pullbackPicardHom p
      (S.picardClass (Stacks.Divisors.invertibleSheaf' (E x.1 (hmem x.1 x.2)))
        (@Stacks.Divisors.isInvertible_invertibleSheaf_picard _ (E x.1 (hmem x.1 x.2))
          (hE x.1 (hmem x.1 x.2))))) =
      ∑ x ∈ F.attach, D.1 x.1 • ((x.1.toWeilDivisor : WeilDivisor Y) : weilDivisorClassGroup Y) :=
    Finset.sum_congr rfl (fun x _ => by rw [hterm x.1 x.2])
  refine Eq.trans ?_ h1.symm
  rw [Finset.sum_attach F (fun Z => D.1 Z • ((Z.toWeilDivisor : WeilDivisor Y) :
    weilDivisorClassGroup Y))]
  conv_lhs => rw [hDsum]
  exact (map_sum (QuotientAddGroup.mk' (principalWeilDivisors Y)) _ F).trans
    (Finset.sum_congr rfl fun Z _ => map_zsmul (QuotientAddGroup.mk' (principalWeilDivisors Y)) _ _)

end KLOS.Neron.Spec.R2.Weil

end
