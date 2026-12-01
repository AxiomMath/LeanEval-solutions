module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Kernel.B1Core
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PicRestrictBase
public import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization

set_option maxSynthPendingDepth 3

/-!
# Ji, (b1): lift of a divisor to the graph closure and restriction to a good fibre

`strictTransform_restrict_fibre'` is the corrected statement of `(b1)` of `Kernel.lean`: the lift
`D'` of `D` to `X'` is only required to push forward to a divisor linearly equivalent to `D`
(the divisor `D` is moved by `div f₀`, `f₀` a local equation at the generic point of the image of
the fibre), and may have exceptional components.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits KLOS.Neron
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.B1

section Helpers

theorem coheight_genericPoint_eq_zero (Y : Scheme.{u}) [IsIntegral Y] :
    coheight (genericPoint Y) = 0 := by
  rw [Order.coheight_eq_zero]
  intro y hy
  exact (genericPoint_specializes y)

theorem isRegPt_of_isIso_stalkMap {A B : Scheme.{u}} (f : A ⟶ B) (a : A) [IsIso (f.stalkMap a)]
    (h : KLOS.IsRegPt a) : KLOS.IsRegPt (f a) := by
  haveI : IsRegularLocalRing (A.presheaf.stalk a) := h
  exact IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap a)).commRingCatIsoToRingEquiv.symm

variable {X X' : Scheme.{u}} (p : X' ⟶ X) (U : X.Opens) [IsIso (p ∣_ U)]

theorem isIso_stalkMap_of_mem (x' : X') (hx : p x' ∈ U) : IsIso (p.stalkMap x') := by
  set y : (p ⁻¹ᵁ U : Scheme.{u}) := ⟨x', hx⟩
  have h : (p ⁻¹ᵁ U).ι ≫ p = (p ∣_ U) ≫ U.ι := (morphismRestrict_ι p U).symm
  haveI : IsOpenImmersion ((p ⁻¹ᵁ U).ι ≫ p) := by rw [h]; infer_instance
  haveI h1 : IsIso (((p ⁻¹ᵁ U).ι ≫ p).stalkMap y) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap ((p ⁻¹ᵁ U).ι ≫ p) y
  haveI h2 : IsIso ((p ⁻¹ᵁ U).ι.stalkMap y) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap (p ⁻¹ᵁ U).ι y
  have h3 : IsIso (p.stalkMap ((p ⁻¹ᵁ U).ι y) ≫ (p ⁻¹ᵁ U).ι.stalkMap y) := by
    rw [← Scheme.Hom.stalkMap_comp]; exact h1
  exact IsIso.of_isIso_comp_right (p.stalkMap ((p ⁻¹ᵁ U).ι y)) ((p ⁻¹ᵁ U).ι.stalkMap y)

end Helpers

section Facts

variable {k : Type u} [Field k] {m : ℕ} {U T : Scheme.{u}}

/-- `T` is regular: `π : T ⟶ U` is smooth over the open `U ⊆ ℙᵐ_k`, so `T` is smooth over `k`. -/
theorem isRegPt_of_settingPn (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π) (t : T) :
    KLOS.IsRegPt t :=
  (((isRegular_tfae T).out 1 2 rfl rfl).mp hS.isRegular_T).2 t

/-- The fibre `T_u` of `π` over a rational point is smooth over `k`, hence regular, hence
normal. -/
theorem fibre_isNormal (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (u : RatPt (j ≫ Pn.toSpec k m)) : IsNormal (fibre π u.1) := by
  haveI := hS.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : Smooth (pullback.snd π u.1) := inferInstance
  exact isNormal_of_isRegular (pullback π u.1) (isRegular_of_smooth_over_field (pullback.snd π u.1))

end Facts

end KLOS.Ji.B1

namespace KLOS.Ji

open B1

variable {X : Scheme.{u}} {k : Type u} [Field k]

section FibreFactorisation

variable {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {f : X ⟶ Spec (.of k)} {m : ℕ}
  {σ : Fin (m + 1) → Γ(L, ⊤)} {X' : Scheme.{u}} {p : X' ⟶ X}
  {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}

/-- **(b1) corrected: lift of `D` to `X'` and restriction to the fibre.**  `D` has a lift `D'` to
`X'` whose push-forward is linearly equivalent to `D` and whose restriction to `C_b` is principal
when `D|_Z` is. -/
theorem strictTransform_restrict_fibre' [CharZero k]
    [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral X'] [IsLocallyNoetherian X']
    (hX : NPVar X k f) (hG : IsGraphClosure σ f X' p q) (hB : IsCodimTwo (baseLocus σ))
    {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (e : Pn k m ≅ projectiveSpaceOver m (Spec (.of k)))
    (ιT : T ⟶ X') (hιT : IsOpenImmersion ιT) (hcomm : ιT ≫ q = π ≫ j ≫ e.hom)
    (u : RatPt (j ≫ Pn.toSpec k m)) [IsIntegral (fibre π u.1)]
    [IsLocallyNoetherian (fibre π u.1)] [IsClosedImmersion (fibreι π u.1 ≫ ιT)]
    {Z : Scheme.{u}} (ι : Z ⟶ X) [IsClosedImmersion ι] [IsIntegral Z] [IsLocallyNoetherian Z]
    (hcont : ∃ g : fibre π u.1 ⟶ Z, g ≫ ι = fibreι π u.1 ≫ ιT ≫ p)
    (hBreg : ∀ x ∈ baseLocus σ, IsRegularLocalRing (X.presheaf.stalk x))
    (hZn : IsNormalScheme Z)
    (D : Div X) (hDfin : D.IsFin) (hξ : ι (genericPoint Z) ∉ D.supp)
    (hD : IsPrincipal Z (restrictDiv ι D)) :
    ∃ D' : Div X', IsPrincipal X (pushDiv p D' - D) ∧ D'.IsFin ∧
      (fibreι π u.1 ≫ ιT) (genericPoint (fibre π u.1)) ∉ D'.supp ∧
      IsPrincipal (fibre π u.1) (restrictDiv (fibreι π u.1 ≫ ιT) D') := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : IsNormal X' := isNormal_of_isNormalScheme hG.isNormal
  haveI : IsNormal Z := isNormal_of_isNormalScheme hZn
  haveI : IsNormal (fibre π u.1) := fibre_isNormal j hS u
  haveI : CompactSpace X := by
    haveI := hX.isProper
    exact QuasiCompact.compactSpace_of_compactSpace f
  haveI : CompactSpace X' := by
    haveI := hG.isProper_p
    exact QuasiCompact.compactSpace_of_compactSpace p
  have hmem : ∀ x : X, x ∈ baseFreeOpen σ ↔ x ∉ baseLocus σ := fun x => Iff.rfl
  have hBc : ∀ x : X, x ∉ baseFreeOpen σ → 2 ≤ coheight x := fun x hx =>
    hB.2 x (by simpa [hmem] using hx)
  have hBr : ∀ x : X, x ∉ baseFreeOpen σ → KLOS.IsRegPt x := fun x hx =>
    hBreg x (by simpa [hmem] using hx)
  haveI : Nonempty (baseFreeOpen σ) := by
    refine ⟨⟨genericPoint X, (hmem _).2 fun hx => ?_⟩⟩
    have := hB.2 _ hx
    rw [coheight_genericPoint_eq_zero] at this
    exact absurd this (by decide)
  haveI := hG.isIso_over
  obtain ⟨g, hg⟩ := hcont
  have hCreg : ∀ c : fibre π u.1, KLOS.IsRegPt (p ((fibreι π u.1 ≫ ιT) c)) := by
    intro c
    by_cases hc : p ((fibreι π u.1 ≫ ιT) c) ∈ baseFreeOpen σ
    · haveI := isIso_stalkMap_of_mem p (baseFreeOpen σ) _ hc
      haveI : IsIso (ιT.stalkMap (fibreι π u.1 c)) :=
        IsOpenImmersion.instIsIsoCommRingCatStalkMap ιT _
      have h1 : KLOS.IsRegPt (ιT (fibreι π u.1 c)) :=
        isRegPt_of_isIso_stalkMap ιT _ (isRegPt_of_settingPn j hS _)
      exact isRegPt_of_isIso_stalkMap p _ h1
    · exact hBr _ hc
  exact exists_lift_principal_restrict p (baseFreeOpen σ) hBc hBr (fibreι π u.1 ≫ ιT) hCreg ι g
    (by rw [hg, Category.assoc]) D hDfin hξ hD

end FibreFactorisation

end KLOS.Ji

end
