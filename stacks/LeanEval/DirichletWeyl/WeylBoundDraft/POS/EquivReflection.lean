module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.LaplacianCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ReflectionKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ReflectionLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.AeDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionCuspidal

set_option maxSynthPendingDepth 3

/-!
# POS-EQUIV-R: `Mop` commutes with the reflection `z ↦ -conj z`

Math: lattice points are real, so `Θ_r(-conj z, τ) = ±Θ_{π r}(z, τ)` (EQ-R1, `POS/Equiv/ReflectionKernel`);
hence `θ*(F ∘ J)_r = ± θ*F_{π r}` (EQ-R2, `POS/Equiv/ReflectionLift`) and `Mvec (F ∘ J) = (Mvec F) ∘ J`
(the signs and the permutation `π` cancel after reindexing the finite sum).  `Mop_reflection` follows on
`DomainL2` via `OriginalReflection.operator_representative` and `Mop_represents`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup ReflectionMatrix
open TernaryThetaPrincipalDomain CompactQuotientL2 TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant

variable {q : ℕ} [NeZero q]

/-- **EQ-R3a**: `Mvec` commutes with the reflection, for `Γ₀(q²)`-invariant sources. -/
theorem Mvec_reflection (b : Bool) (F : ℍ → ℂ)
    (hF : ∀ g : Gamma0 (q*q), ∀ z, F (g.val • z) = F z) (z : ℍ) :
    Mvec (q := q) b (fun w => F (J • w)) z = Mvec (q := q) b F (J • z) := by
  cases b
  · simp only [Mvec, AffineVectorInverse.even, shintaniVec, lift_reflection_even _ _ hF,
      even_reflection]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    beta_reduce
    congr 1
    refine Fintype.sum_equiv (Function.Involutive.toPerm (resRefl (q*q)) (resRefl_involutive (q*q))) _ _ ?_
    intro r
    simp [Function.Involutive.toPerm, resRefl_involutive]
  · simp only [Mvec, AffineVectorInverse.odd, shintaniVec, lift_reflection_odd _ _ hF,
      odd_reflection]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    beta_reduce
    congr 1
    refine Fintype.sum_equiv (Function.Involutive.toPerm (resRefl (q*q)) (resRefl_involutive (q*q))) _ _ ?_
    intro r
    simp [Function.Involutive.toPerm, resRefl_involutive]

/-- `Mvec` only depends on the a.e. class of the source. -/
theorem Mvec_congr_ae (b : Bool) {F G : ℍ → ℂ} (h : F =ᵐ[volume] G) :
    Mvec (q := q) b F = Mvec (q := q) b G := by
  have hs : shintaniVec (q := q) b F = shintaniVec (q := q) b G := by
    funext r τ
    cases b <;>
    · simp only [shintaniVec, TernaryThetaAffineProjectedLifts.even,
        TernaryThetaAffineProjectedLifts.odd]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae h] with w hw
      rw [hw]
  funext z
  cases b <;> simp only [Mvec, hs]

/-- `Mvec` is `Γ₀(q²)`-invariant in `z`. -/
theorem Mvec_invariant (b : Bool) (F : ℍ → ℂ) (g : Gamma0 (q*q)) (z : ℍ) :
    Mvec (q := q) b F (g.val • z) = Mvec (q := q) b F z := by
  cases b
  · exact AffineVectorInverse.even_invariant _ g z
  · exact AffineVectorInverse.odd_invariant _ g z

/-- **`Mop` commutes with the reflection `z ↦ -conj z` on reflection eigenvectors of the regular class**
(`R f = par • f`, `f` cuspidal with regular representative `F`): `R (Mop b f) = par • Mop b f`. -/
theorem Mop_reflection_eigen (b : Bool) (par : ℂ) {g : DomainL2 (q*q)} {F : ℍ → ℂ}
    (hg : g ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)))
    (hF : IsRegTest q F) (hev : DeltaEigenAE q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) g
      =ᵐ[volume.restrict (domain (q*q))] F)
    (hR : OriginalReflection.operator (1 : DirichletCharacter ℂ (q*q)) g = par • g) :
    OriginalReflection.operator (1 : DirichletCharacter ℂ (q*q)) (Mop b g) = par • Mop b g := by
  have hFinv : ∀ γ : Gamma0 (q*q), ∀ z, F (γ.val • z) = F z := fun γ z => hF.1.gamma0_inv γ.val γ.property z
  have hgF : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) g =ᵐ[volume] F :=
    ae_eq_of_ae_principal (representative_gamma0_invariant _) hFinv hrep
  have hM : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (Mop b g) =ᵐ[volume] Mvec (q := q) b F :=
    ae_eq_of_ae_principal (representative_gamma0_invariant _) (Mvec_invariant b _)
      (Mop_represents b hg hF hev hrep)
  -- `F ∘ J = par • F` a.e.
  have hFJ : (fun w => F (J • w)) =ᵐ[volume] par • F := by
    have h1 := OriginalReflection.operator_representative (1 : DirichletCharacter ℂ (q*q)) g
    rw [hR] at h1
    have h2 := (measurePreserving_smul J volume).quasiMeasurePreserving.ae_eq_comp hgF
    have h3 := CuspidalZeroMode.representative_smul (1 : DirichletCharacter ℂ (q*q)) par g
    filter_upwards [h1, h2, h3, hgF] with z a1 a2 a3 a4
    simp only [Function.comp_def] at a2
    rw [← a2, ← a1, a3]
    simp [a4]
  apply DomainL2_eq_of_ae_principal
  have hA := OriginalReflection.operator_representative (1 : DirichletCharacter ℂ (q*q)) (Mop b g)
  have hA' := (measurePreserving_smul J volume).quasiMeasurePreserving.ae_eq_comp hM
  have h3 := CuspidalZeroMode.representative_smul (1 : DirichletCharacter ℂ (q*q)) par (Mop b g)
  have hC : Mvec (q := q) b (fun w => F (J • w)) = par • Mvec (q := q) b F := by
    rw [Mvec_congr_ae b hFJ, Mvec_smul]
  refine ae_restrict_of_ae ?_
  filter_upwards [hA, hA', h3, hM] with z a1 a2 a3 a4
  simp only [Function.comp_def] at a2
  have := congrFun hC z
  rw [Mvec_reflection b F hFinv z] at this
  rw [a1, a2, a3, Pi.smul_apply, a4]
  exact this

end DirichletWeylBound.POS
