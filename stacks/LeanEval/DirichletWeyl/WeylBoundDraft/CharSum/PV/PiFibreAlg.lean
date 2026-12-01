module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.Setup
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Fibre

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# PV: `X' ≅ 𝔸¹_{T'} ∖ {w(w-1)(rw-1) = 0}` at the level of rings

The coordinate ring `𝔽_p[r,w][1/(r(r-1)w(w-1)(rw-1))]` of `X'` is isomorphic, as an algebra over
`T' = 𝔽_p[r][1/(r(r-1))]`, to the family ring `famRing r = T'[w][1/(w(w-1)(rw-1))]`.  Hence the fibres
of `π : X' → T'` are the curves `𝔸¹ ∖ {0,1,1/r}` of `FibreSheaf.Fibre`.
-/

@[expose] public noncomputable section

open Polynomial

namespace DirichletWeylBound.CharSum.Sheaf

variable (p : ℕ) [Fact p.Prime]

/-- The coordinate `r ∈ T'`. -/
abbrev tR : tRing p := algebraMap (ZMod p)[X] (tRing p) Polynomial.X

theorem isUnit_tR : IsUnit (tR p) ∧ IsUnit (tR p - 1) := by
  have h : IsUnit (algebraMap (ZMod p)[X] (tRing p)
      ((Polynomial.X : (ZMod p)[X]) * (Polynomial.X - 1))) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, IsUnit.mul_iff] at h
  simpa using h

/-- `X' ≅ famRing r` over `T'`: for any ring map `φ : T' → O(X')` with `φ r = r`, there is a ring
isomorphism `O(X') ≃ T'[w][1/(w(w-1)(rw-1))]` compatible with the `T'`-structures. -/
theorem exists_ringEquiv_arrangementRing_famRing
    (φ : tRing p →+* arrangementRing (ZMod p))
    (hφ : φ (tR p) = algebraMap (MvPolynomial (Fin 2) (ZMod p)) (arrangementRing (ZMod p))
      (MvPolynomial.X 0)) :
    ∃ e : arrangementRing (ZMod p) ≃+* famRing (tR p),
      ∀ t, e (φ t) = algebraMap (tRing p) (famRing (tR p)) t := by
  classical
  set A := arrangementRing (ZMod p)
  set F := famRing (tR p)
  set r : A := algebraMap (MvPolynomial (Fin 2) (ZMod p)) A (MvPolynomial.X 0) with hr
  set w : A := algebraMap (MvPolynomial (Fin 2) (ZMod p)) A (MvPolynomial.X 1) with hw
  have hAu : IsUnit (algebraMap (MvPolynomial (Fin 2) (ZMod p)) A (arrangementPoly (ZMod p))) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hAu' : IsUnit (r * (r - 1) * w * (w - 1) * (r * w - 1)) := by
    simpa [arrangementPoly, hr, hw] using hAu
  rw [IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.mul_iff] at hAu'
  obtain ⟨⟨⟨⟨hu0, hu1⟩, hu2⟩, hu3⟩, hu4⟩ := hAu'
  -- the map `F → A`
  have hev : Polynomial.eval₂RingHom φ w (fibrePoly (tR p)) = w * (w - 1) * (r * w - 1) := by
    simp [fibrePoly, hφ]
  let ψ : F →+* A := IsLocalization.Away.lift (S := F) (fibrePoly (tR p))
    (g := (Polynomial.eval₂RingHom φ w)) (by
      rw [hev]; exact (hu2.mul hu3).mul hu4)
  have hψX : ∀ q : (tRing p)[X], ψ (algebraMap (tRing p)[X] F q) = Polynomial.eval₂RingHom φ w q :=
    fun q => IsLocalization.lift_eq _ _
  have hAlg : ∀ t : tRing p, algebraMap (tRing p) F t = algebraMap (tRing p)[X] F (Polynomial.C t) :=
    fun t => by
      rw [IsScalarTower.algebraMap_apply (tRing p) (tRing p)[X] F]; rfl
  have hψT : ∀ t, ψ (algebraMap (tRing p) F t) = φ t := fun t => by
    rw [hAlg, hψX]; simp
  -- the map `A → F`
  obtain ⟨hρ0, hρ1⟩ := isUnit_tR p
  set ρ : F := algebraMap (tRing p) F (tR p) with hρ
  set x : F := algebraMap (tRing p)[X] F Polynomial.X with hx
  have hFu : IsUnit (x * (x - 1) * (ρ * x - 1)) := by
    have := (IsLocalization.Away.algebraMap_isUnit (S := F) (fibrePoly (tR p)))
    have e : x * (x - 1) * (ρ * x - 1) = algebraMap (tRing p)[X] F (fibrePoly (tR p)) := by
      simp [fibrePoly, hx, hρ, hAlg]
    rw [e]; exact this
  let φ0 : A →+* F := IsLocalization.Away.lift (S := A) (arrangementPoly (ZMod p))
    (g := MvPolynomial.eval₂Hom (algebraMap (ZMod p) F) ![ρ, x]) (by
      have : MvPolynomial.eval₂Hom (algebraMap (ZMod p) F) ![ρ, x] (arrangementPoly (ZMod p)) =
          ρ * (ρ - 1) * (x * (x - 1) * (ρ * x - 1)) := by
        simp [arrangementPoly]; ring
      rw [this]
      exact ((hρ0.map _).mul (by simpa using hρ1.map (algebraMap (tRing p) F))).mul hFu)
  have hφ0X : ∀ q, φ0 (algebraMap (MvPolynomial (Fin 2) (ZMod p)) A q) =
      MvPolynomial.eval₂Hom (algebraMap (ZMod p) F) ![ρ, x] q :=
    fun q => IsLocalization.lift_eq _ _
  have hzmod : ∀ {S : Type} [Semiring S] (f g : ZMod p →+* S) (c : ZMod p), f c = g c :=
    fun f g c => congrArg (fun h : ZMod p →+* _ => h c) (RingHom.ext_zmod f g)
  have hφ0r : φ0 r = ρ := by
    rw [hr, hφ0X]; simp
  have hφ0w : φ0 w = x := by
    rw [hw, hφ0X]; simp
  have hψx : ψ x = w := by
    rw [hx, hψX]; simp
  have hφ0T : ∀ t, φ0 (φ t) = algebraMap (tRing p) F t := by
    intro t
    have : (φ0.comp φ) = algebraMap (tRing p) F := by
      refine IsLocalization.ringHom_ext (Submonoid.powers
        ((Polynomial.X : (ZMod p)[X]) * (Polynomial.X - 1))) ?_
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · exact hzmod (((φ0.comp φ).comp (algebraMap _ (tRing p))).comp Polynomial.C)
          (((algebraMap (tRing p) F).comp (algebraMap _ (tRing p))).comp Polynomial.C) c
      · simp only [RingHom.comp_apply]
        rw [hφ, hφ0r]
    exact congrArg (fun h : tRing p →+* F => h t) this
  have h1 : ψ.comp φ0 = RingHom.id A := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (arrangementPoly (ZMod p))) ?_
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact hzmod (((ψ.comp φ0).comp (algebraMap _ A)).comp MvPolynomial.C)
        (((RingHom.id A).comp (algebraMap _ A)).comp MvPolynomial.C) c
    · fin_cases i
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        show ψ (φ0 r) = r
        rw [hφ0r, hρ, hψT, hφ]
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        show ψ (φ0 w) = w
        rw [hφ0w, hψx]
  have h2 : φ0.comp ψ = RingHom.id F := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (fibrePoly (tR p))) ?_
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [← hAlg, hψT, hφ0T]
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [← hx, hψx, hφ0w]
  exact ⟨RingEquiv.ofRingHom φ0 ψ h2 h1, hφ0T⟩

open AlgebraicGeometry CategoryTheory in
/-- The topological Krull dimension of the fibre of `Spec S → Spec R` over `𝔭` is the Krull
dimension of the fibre ring `κ(𝔭) ⊗ S`. -/
theorem topologicalKrullDim_fiber_eq_ringKrullDim (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (𝔭 : PrimeSpectrum R) :
    topologicalKrullDim ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber 𝔭) =
      ringKrullDim (𝔭.asIdeal.Fiber S) := by
  let i := Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R S 𝔭)
  have h := IsHomeomorph.topologicalKrullDim_eq _ i.hom.homeomorph.isHomeomorph
  change topologicalKrullDim ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber 𝔭) =
    topologicalKrullDim (Spec (CommRingCat.of (𝔭.asIdeal.Fiber S))) at h
  rw [h, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  rfl

open AlgebraicGeometry CategoryTheory in
/-- **The fibres of `π : X' → T'` have dimension one**: for any ring map `φ : T' → O(X')` with
`φ r = r`, the fibre of `Spec φ` over any point has topological Krull dimension `≤ 1`. -/
theorem topologicalKrullDim_fiber_le_one
    (φ : tRing p →+* arrangementRing (ZMod p))
    (hφ : φ (tR p) = algebraMap (MvPolynomial (Fin 2) (ZMod p)) (arrangementRing (ZMod p))
      (MvPolynomial.X 0)) (𝔭 : PrimeSpectrum (tRing p)) :
    topologicalKrullDim ((Spec.map (CommRingCat.ofHom φ)).fiber 𝔭) ≤ 1 := by
  obtain ⟨e, he⟩ := exists_ringEquiv_arrangementRing_famRing p φ hφ
  letI : Algebra (tRing p) (arrangementRing (ZMod p)) := φ.toAlgebra
  let e' : arrangementRing (ZMod p) ≃ₐ[tRing p] famRing (tR p) :=
    { e with commutes' := fun t => he t }
  have h1 := topologicalKrullDim_fiber_eq_ringKrullDim (tRing p) (arrangementRing (ZMod p)) 𝔭
  have h2 := topologicalKrullDim_fiber_eq_ringKrullDim (tRing p) (famRing (tR p)) 𝔭
  have h3 : ringKrullDim (𝔭.asIdeal.Fiber (arrangementRing (ZMod p))) =
      ringKrullDim (𝔭.asIdeal.Fiber (famRing (tR p))) :=
    ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R := tRing p)
      (A₁ := 𝔭.asIdeal.ResidueField)) e').toRingEquiv
  have h4 : topologicalKrullDim ((Spec.map (CommRingCat.ofHom (algebraMap (tRing p)
      (famRing (tR p))))).fiber 𝔭) = 1 := by
    let i := Arrow.leftFunc.mapIso (fibreFamIso (tR p) 𝔭)
    have h5 := IsHomeomorph.topologicalKrullDim_eq _ i.hom.homeomorph.isHomeomorph
    exact h5.trans (isCurve_famStructure _).topologicalKrullDim_eq_one
  change topologicalKrullDim ((Spec.map (CommRingCat.ofHom (algebraMap (tRing p)
    (arrangementRing (ZMod p))))).fiber 𝔭) ≤ 1
  rw [h1, h3, ← h2, h4]

end DirichletWeylBound.CharSum.Sheaf
