module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Kernel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCMap
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDm
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCD
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCE
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
end Ext

end KLOS.Ji

end
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Neron

universe u

namespace KLOS.Ji

namespace Ext

section NoHk

variable {X : Scheme.{u}} {k : Type u} [Field k]
variable {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {f : X ⟶ Spec (.of k)} {m : ℕ}
  {σ : Fin (m + 1) → Γ(L, ⊤)} {X' : Scheme.{u}} {p : X' ⟶ X}
  {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}

/-- `exists_multiple_linEquiv_hyperplane'` without the (unused) finite-generation hypothesis on `k`. -/
theorem exists_multiple_linEquiv_hyperplane_nohk [CharZero k]
    [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral X'] [IsLocallyNoetherian X']
    (hX : NPVar X k f) (hG : IsGraphClosure σ f X' p q) (hB : IsCodimTwo (baseLocus σ))
    {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (e : Pn k m ≅ projectiveSpaceOver m (Spec (.of k)))
    (ιT : T ⟶ X') (hιT : IsOpenImmersion ιT) (hcomm : ιT ≫ q = π ≫ j ≫ e.hom)
    (u : RatPt (j ≫ Pn.toSpec k m)) (hu : SpecKerTorsion π u.1)
    [IsIntegral (fibre π u.1)] [IsLocallyNoetherian (fibre π u.1)]
    [IsClosedImmersion (fibreι π u.1 ≫ ιT)]
    (hirr : ∀ y : projectiveSpaceOver m (Spec (.of k)), coheight y = 1 →
      IsIrreducible (q ⁻¹' closure {y}))
    (H : Div X) (hH : HasDivClass L H)
    (D' : Div X') (hDfin : D'.IsFin)
    (hξD : (fibreι π u.1 ≫ ιT) (genericPoint (fibre π u.1)) ∉ D'.supp)
    (hD : IsPrincipal (fibre π u.1) (restrictDiv (fibreι π u.1 ≫ ιT) D')) :
    ∃ (n : ℕ) (a : ℤ), 0 < n ∧ IsPrincipal X (n • pushDiv p D' - a • H) := by
  obtain ⟨n₀, hn₀, g, hg0, hg⟩ :=
    exists_principal_multiple_on_T j hS e ιT hιT hcomm u hu D' hDfin hξD hD
  set G : Div X' := n₀ • D' - divisorOf g with hGdef
  have hGs : ∀ x : CodimOne X', G x ≠ 0 → x.1 ∉ Set.range ιT.base := by
    intro x hx hxT
    apply hx
    have := hg x hxT
    show (n₀ • D') x - X'.ord g x.1 = 0
    rw [this, Pi.smul_apply, nsmul_eq_mul, sub_self]
  obtain ⟨n, a, hn, hpr⟩ :=
    goodMod_pushDiv_of_not_mem_range hX hG hB j hS e ιT hιT hcomm hirr H hH G hGs
  have hprinc : IsPrincipal X (pushDiv p (divisorOf g)) :=
    (cl_graph_kernel σ hG hB).1 _ ⟨g, hg0, fun x => rfl⟩
  refine ⟨n * n₀, a, Nat.mul_pos hn hn₀, ?_⟩
  have h1 : n₀ • pushDiv p D' = pushDiv p G + pushDiv p (divisorOf g) := by
    rw [hGdef, pushDiv_sub, ← pushDiv_nsmul]; abel
  have h2 : (n * n₀) • pushDiv p D' - a • H =
      (n • pushDiv p G - a • H) + n • pushDiv p (divisorOf g) := by
    rw [mul_smul, h1, smul_add]; abel
  rw [h2]
  exact hpr.add (isPrincipal_nsmul' hprinc n)

/-- **`lefschetzGood_of_goodFibre` without finite generation of `k`.**  The hypothesis
`Algebra.EssFiniteType ℚ k` of `lefschetzGood_of_goodFibre` is not used in its proof (the torsion
input enters only through `hu`); this copy drops it, so that it can be applied over an arbitrary
field (the extension `K`). -/
theorem lefschetzGood_of_goodFibre_nohk [CharZero k]
    [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral X'] [IsLocallyNoetherian X']
    (hX : NPVar X k f) (hG : IsGraphClosure σ f X' p q) (hB : IsCodimTwo (baseLocus σ))
    (e : Pn k m ≅ projectiveSpaceOver m (Spec (.of k)))
    {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (ιT : T ⟶ X') (hιT : IsOpenImmersion ιT) (hcomm : ιT ≫ q = π ≫ j ≫ e.hom)
    (u : RatPt (j ≫ Pn.toSpec k m)) (hu : SpecKerTorsion π u.1)
    {Z : Scheme.{u}} (ι : Z ⟶ X) [IsClosedImmersion ι] [IsIntegral Z] [IsLocallyNoetherian Z]
    (hZ : IsNormalScheme Z) (hdim : topologicalKrullDim X = topologicalKrullDim Z + 1)
    (hcont : ∃ g : fibre π u.1 ⟶ Z, g ≫ ι = fibreι π u.1 ≫ ιT ≫ p)
    [IsIntegral (fibre π u.1)] [IsLocallyNoetherian (fibre π u.1)]
    [IsClosedImmersion (fibreι π u.1 ≫ ιT)]
    (hL : Scheme.Modules.IsAmple X L) (H : Div X) (hH : HasDivClass L H) (hHfin : H.IsFin)
    (hξH : ι (genericPoint Z) ∉ H.supp) (hZ1 : 1 ≤ topologicalKrullDim Z)
    (hproj : IsProper (ι ≫ f))
    (hBreg : ∀ x ∈ baseLocus σ, IsRegularLocalRing (X.presheaf.stalk x))
    (hCart : ∀ D : Div X, D.IsFin → ι (genericPoint Z) ∉ D.supp →
      ∀ w : CodimOne Z, IsCartierAt D (ι w.1))
    (hirr : ∀ y : projectiveSpaceOver m (Spec (.of k)), coheight y = 1 →
      IsIrreducible (q ⁻¹' closure {y})) :
    LefschetzGood ι := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : IsNormal Z := isNormal_of_isNormalScheme hZ
  refine ⟨inferInstance, inferInstance, hZ, fun D hDfin hξ => ⟨hCart D hDfin hξ, fun hD => ?_⟩⟩
  obtain ⟨D', hlin, hD'fin, hξD, hDp⟩ :=
    strictTransform_restrict_fibre' hX hG hB j hS e ιT hιT hcomm u ι hcont hBreg hZ D hDfin hξ hD
  obtain ⟨n, a, hn, hprin⟩ :=
    exists_multiple_linEquiv_hyperplane_nohk hX hG hB j hS e ιT hιT hcomm u hu hirr H hH D' hD'fin hξD hDp
  have hprin' : IsPrincipal X (n • D - a • H) := by
    have h1 : n • D - a • H = (n • pushDiv p D' - a • H) - n • (pushDiv p D' - D) := by
      ext x; simp [sub_eq_add_neg]; ring
    rw [h1]
    exact IsPrincipal.sub hprin (isPrincipal_nsmul' hlin n)
  have ha : a = 0 := eq_zero_of_isPrincipal_restrict_smul' hX.normal hL H hH ι hZ hZ1 hproj hξH a
    (Glue.isPrincipal_restrict_smul_of_isPrincipal ι D H hDfin hHfin (hCart D hDfin hξ)
      (hCart H hHfin hξH) hξ hξH n a hprin' hD)
  subst ha
  exact ⟨n, hn, by simpa using hprin'⟩

end NoHk


