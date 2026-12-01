module

public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.RationalSystem
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.RationalSystemPoints
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.QuadraticTower
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTraceFormulaPow

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Point comparison for the `𝔽_q`-model of a Kummer sheaf
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial Stacks.EtaleCohomology

universe u

namespace ChowlaDraft
namespace LocalModel
namespace RationalSystem

attribute [local instance] HasDerivedCategory.standard

variable {Fq : Type u} [Field Fq] [Fintype Fq] {n : ℕ} (G₀ : MvPolynomial (Fin n) Fq)
  (hF : ringChar Fq ≠ 2) [ConnectedSpace (Spec (.of (PrincipalOpenRing Fq n G₀)))]
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- Trace of a power of the rational stalk Frobenius at a closed point of `U_{G₀}`. -/
theorem trace_stalkFrobenius_pow (y : closedPoints (Spec (.of (PrincipalOpenRing Fq n G₀))))
    [Fintype ((Spec (.of (PrincipalOpenRing Fq n G₀))).residueField y.1)]
    [DecidableEq ((Spec (.of (PrincipalOpenRing Fq n G₀))).residueField y.1)] (m : ℕ) :
    haveI : IsNoetherian (Spec (.of (PrincipalOpenRing Fq n G₀))) := inferInstance
    LinearMap.trace ℚ_[ℓ] _
      (LAdicSheaf.rationalStalkFrobenius (site G₀) ((site G₀).obj _ (contains G₀)) ℓ
        (LAdicSheaf.representationSheaf (site G₀) ((site G₀).obj _ (contains G₀)) (point G₀)
          (character G₀ hF ℓ) (continuous_character G₀ hF ℓ)) y.1
        (finite_residueField (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) y.1 y.2) ^ m) =
    (((quadraticChar _ (Stacks.ArtinSchreier.residueRingHom (PrincipalOpenRing Fq n G₀) y.1
      (algebraMap (MvPolynomial (Fin n) Fq) _ G₀)) ^ m : ℤ)) : ℚ_[ℓ]) := by
  haveI : IsNoetherian (Spec (.of (PrincipalOpenRing Fq n G₀))) := inferInstance
  rw [trace_rationalStalkFrobenius_representationSheaf_pow (site G₀)
    ((site G₀).obj _ (contains G₀)) (point G₀) (specStructureMap Fq (PrincipalOpenRing Fq n G₀))
    (character G₀ hF ℓ) (continuous_character G₀ hF ℓ) y m]
  have := QuadraticCover.quadraticCoverCharacter_geometricFrobeniusFamily (isUnit_two G₀ hF)
    (isUnit_G G₀) (point G₀) ℓ (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) y
  change (((QuadraticCover.quadraticCoverCharacter (isUnit_two G₀ hF) (isUnit_G G₀) (point G₀) ℓ
    (geometricFrobeniusFamily _ (point G₀) y) : GL (Fin 1) ℚ_[ℓ]) :
      Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) ^ m).trace = _
  rw [this, ← map_pow]
  simp

open Stacks.ArtinSchreier in
/-- **Point comparison.** For a finite extension `E/𝔽_q` of degree `d`, the sum over closed points
`x` of `U_{G₀}` with `deg x ∣ d` of `deg x · Tr(π_x^{d/deg x})` is `∑_{v ∈ E^n} χ_E(G₀(v))`. -/
theorem finsum_closedPoints_trace_eq_sum (E : Type u) [Field E] [Fintype E] [DecidableEq E]
    [Algebra Fq E] (d : ℕ) (hdE : Module.finrank Fq E = d) :
    haveI : IsNoetherian (Spec (.of (PrincipalOpenRing Fq n G₀))) := inferInstance
    ∑ᶠ (x : closedPoints (Spec (.of (PrincipalOpenRing Fq n G₀))))
        (_ : residueDegree (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) x.1 ∣ d),
      (residueDegree (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) x.1 : ℚ_[ℓ]) *
        LinearMap.trace ℚ_[ℓ] _
          (LAdicSheaf.rationalStalkFrobenius (site G₀) ((site G₀).obj _ (contains G₀)) ℓ
            (LAdicSheaf.representationSheaf (site G₀) ((site G₀).obj _ (contains G₀)) (point G₀)
              (character G₀ hF ℓ) (continuous_character G₀ hF ℓ)) x.1
            (finite_residueField (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) x.1 x.2) ^
            (d / residueDegree (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) x.1)) =
      ((∑ v : Fin n → E,
        quadraticChar E (MvPolynomial.eval v (MvPolynomial.map (algebraMap Fq E) G₀)) : ℤ) :
          ℚ_[ℓ]) := by
  classical
  haveI : IsNoetherian (Spec (.of (PrincipalOpenRing Fq n G₀))) := inferInstance
  haveI : Finite (PrincipalOpenRing Fq n G₀ →ₐ[Fq] E) :=
    Finite.of_equiv _ (algHomAwayEquivField G₀ E).symm
  haveI : Fintype (PrincipalOpenRing Fq n G₀ →ₐ[Fq] E) := Fintype.ofFinite _
  have hE2 : ringChar E ≠ 2 := by
    have : ringChar E = ringChar Fq := by
      haveI := ringChar.charP Fq
      haveI : CharP E (ringChar Fq) :=
        charP_of_injective_algebraMap (algebraMap Fq E).injective (ringChar Fq)
      exact ringChar.eq E _
    rwa [this]
  let c : Spec (CommRingCat.of (PrincipalOpenRing Fq n G₀)) → ℚ_[ℓ] := fun x =>
    if h : Finite ((Spec (.of (PrincipalOpenRing Fq n G₀))).residueField x) then
      letI := Fintype.ofFinite ((Spec (.of (PrincipalOpenRing Fq n G₀))).residueField x)
      (((quadraticChar _ (residueRingHom (PrincipalOpenRing Fq n G₀) x (algebraMap (MvPolynomial (Fin n) Fq) (PrincipalOpenRing Fq n G₀) G₀)) ^
        (d / residueDegree (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) x) : ℤ)) : ℚ_[ℓ])
    else 0
  let F : (PrincipalOpenRing Fq n G₀ →ₐ[Fq] E) → ℚ_[ℓ] := fun φ =>
    ((quadraticChar E (φ (algebraMap (MvPolynomial (Fin n) Fq) (PrincipalOpenRing Fq n G₀) G₀)) : ℤ) : ℚ_[ℓ])
  have hF' : ∀ (x : Spec (CommRingCat.of (PrincipalOpenRing Fq n G₀))) (σ : residueEmbeddings (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) E x),
      F ((algHomEquivSigma Fq (PrincipalOpenRing Fq n G₀) E).symm ⟨x, σ⟩) = c x := by
    intro x σ
    have hinj : Function.Injective σ.1.hom := σ.1.hom.injective
    haveI hfin : Finite ((Spec (.of (PrincipalOpenRing Fq n G₀))).residueField x) :=
      Finite.of_injective _ hinj
    letI := Fintype.ofFinite ((Spec (.of (PrincipalOpenRing Fq n G₀))).residueField x)
    have hφ := algHomEquivSigma_symm_apply Fq (PrincipalOpenRing Fq n G₀) E x σ
      (algebraMap (MvPolynomial (Fin n) Fq) (PrincipalOpenRing Fq n G₀) G₀)
    have hdvd := (isClosed_and_dvd_of_residueEmbeddings _ E x σ).2
    rw [hdE] at hdvd
    have hm : Fintype.card E = Fintype.card
        ((Spec (.of (PrincipalOpenRing Fq n G₀))).residueField x) ^
          (d / residueDegree (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) x) := by
      rw [Fintype.card_eq_nat_card (α := E), Fintype.card_eq_nat_card (α :=
        (Spec (.of (PrincipalOpenRing Fq n G₀))).residueField x),
        natCard_residueField_eq_pow_residueDegree (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) x, ← pow_mul, Nat.mul_div_cancel' hdvd,
        Module.natCard_eq_pow_finrank (K := Fq) (V := E), hdE, Nat.card_eq_fintype_card]
    have hκ : ringChar ((Spec (.of (PrincipalOpenRing Fq n G₀))).residueField x) ≠ 2 := by
      intro h
      have hc : CharP ((Spec (.of (PrincipalOpenRing Fq n G₀))).residueField x) 2 :=
        ringChar.eq_iff.1 h
      have h2 : (2 : (Spec (.of (PrincipalOpenRing Fq n G₀))).residueField x) = 0 := by
        exact_mod_cast CharP.cast_eq_zero _ 2
      apply Ring.two_ne_zero hE2
      have h3 := congrArg σ.1.hom h2
      rwa [map_ofNat, map_zero] at h3
    simp only [F, c, dif_pos hfin, hφ]
    congr 2
    exact quadraticChar_ringHom σ.1.hom hκ _ hm _
  have h1 := sum_algHom_eq_finsum Fq (PrincipalOpenRing Fq n G₀) E c F hF'
  rw [hdE] at h1
  have h2 : ∑ φ : PrincipalOpenRing Fq n G₀ →ₐ[Fq] E, F φ =
      ((∑ v : Fin n → E,
        quadraticChar E (MvPolynomial.eval v (MvPolynomial.map (algebraMap Fq E) G₀)) : ℤ) :
          ℚ_[ℓ]) := by
    have e2 : ∑ φ : PrincipalOpenRing Fq n G₀ →ₐ[Fq] E, F φ =
        ∑ v : {v : Fin n → E // MvPolynomial.aeval v G₀ ≠ 0},
          ((quadraticChar E (MvPolynomial.aeval v.1 G₀) : ℤ) : ℚ_[ℓ]) := by
      rw [← Equiv.sum_comp (algHomAwayEquivField G₀ E)]
      refine Finset.sum_congr rfl fun φ _ => ?_
      simp only [F]
      rw [algHomAwayEquivField_apply_algebraMap]
    rw [e2, ← Finset.sum_subtype (Finset.univ.filter (fun v : Fin n → E =>
      MvPolynomial.aeval v G₀ ≠ 0)) (p := fun v => MvPolynomial.aeval v G₀ ≠ 0) (by simp)
      (fun v => ((quadraticChar E (MvPolynomial.aeval v G₀) : ℤ) : ℚ_[ℓ]))]
    rw [Finset.sum_filter_of_ne (p := fun v : Fin n → E => MvPolynomial.aeval v G₀ ≠ 0)
      (f := fun v => ((quadraticChar E (MvPolynomial.aeval v G₀) : ℤ) : ℚ_[ℓ]))
      (fun v _ h => by
        by_contra hv
        exact h (by rw [hv]; simp))]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  refine Eq.trans ?_ (h1.symm.trans h2)
  refine finsum_congr fun x => finsum_congr fun hx => ?_
  haveI hfin := finite_residueField (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) x.1 x.2
  letI := Fintype.ofFinite ((Spec (.of (PrincipalOpenRing Fq n G₀))).residueField x.1)
  rw [trace_stalkFrobenius_pow G₀ hF ℓ x, nsmul_eq_mul]
  simp only [c, dif_pos hfin]

end RationalSystem
end LocalModel
end ChowlaDraft
