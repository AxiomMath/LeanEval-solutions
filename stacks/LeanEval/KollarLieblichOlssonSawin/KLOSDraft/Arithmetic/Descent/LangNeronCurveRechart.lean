module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveCover
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NodesLntAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveRestrict

set_option maxSynthPendingDepth 3

/-!
# Sub-lemma G-a: shrinking the chart so that the relative Jacobian has a maximal constant pair
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  TensorProduct KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.G

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {J : Over (Spec (CommRingCat.of A))} [GrpObj J]


section Transport

variable {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] [Algebra k R₁] [Algebra k R₂]

/-- `id ⊗ ρ : k ⊗ R₁ → k ⊗ R₂`. -/
def tensorMapK (ρ : R₁ →ₐ[k] R₂) : k ⊗[k] R₁ →ₐ[k] k ⊗[k] R₂ :=
  Algebra.TensorProduct.map (AlgHom.id k k) ρ

theorem lid_tensorMapK (ρ : R₁ →ₐ[k] R₂) (x : k ⊗[k] R₁) :
    Algebra.TensorProduct.lid k R₂ (tensorMapK ρ x) = ρ (Algebra.TensorProduct.lid k R₁ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tensorMapK]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem tensorMapK_injective (ρ : R₁ →ₐ[k] R₂) (hρ : Function.Injective ρ) :
    Function.Injective (tensorMapK ρ) := by
  intro x y hxy
  have := congrArg (Algebra.TensorProduct.lid k R₂) hxy
  rw [lid_tensorMapK, lid_tensorMapK] at this
  exact (Algebra.TensorProduct.lid k R₁).injective (hρ this)

/-- The localisation map `(k ⊗ R₁)_{f₀} → k ⊗ R₂` induced by `id ⊗ ρ` when `f₀` becomes a unit. -/
def tensorLoc (ρ : R₁ →ₐ[k] R₂) (f₀ : k ⊗[k] R₁) (hu : IsUnit (tensorMapK ρ f₀)) :
    Localization.Away f₀ →ₐ[k] k ⊗[k] R₂ :=
  IsLocalization.liftAlgHom (M := Submonoid.powers f₀) (f := tensorMapK ρ) (by
    rintro ⟨y, n, rfl⟩
    simpa using hu.pow n)

theorem tensorLoc_algebraMap (ρ : R₁ →ₐ[k] R₂) (f₀ : k ⊗[k] R₁) (hu : IsUnit (tensorMapK ρ f₀))
    (x : k ⊗[k] R₁) :
    tensorLoc ρ f₀ hu (algebraMap _ (Localization.Away f₀) x) = tensorMapK ρ x := by
  simp [tensorLoc]

theorem tensorLoc_injective [IsDomain (k ⊗[k] R₁)] (ρ : R₁ →ₐ[k] R₂) (hρ : Function.Injective ρ)
    (f₀ : k ⊗[k] R₁) (hf₀ : f₀ ≠ 0) (hu : IsUnit (tensorMapK ρ f₀)) :
    Function.Injective (tensorLoc ρ f₀ hu) := by
  have hT := tensorMapK_injective ρ hρ
  refine (IsLocalization.lift_injective_iff (M := Submonoid.powers f₀) _).2 ?_
  intro x y
  have hAinj : Function.Injective (algebraMap (k ⊗[k] R₁) (Localization.Away f₀)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hf₀)
  exact ⟨fun h => by rw [hAinj h], fun h => by rw [hT h]⟩

/-- If `ρ : R₁ → R₂` is a localisation at `s`, then `tensorLoc` is a localisation at one element. -/
theorem tensorLoc_surj (ρ : R₁ →ₐ[k] R₂) (s : R₁) (hs : IsUnit (ρ s))
    (hsurj : ∀ y : R₂, ∃ (x : R₁) (n : ℕ), y * (ρ s) ^ n = ρ x)
    (f₀ : k ⊗[k] R₁) (hu : IsUnit (tensorMapK ρ f₀)) :
    ∃ g₁ : Localization.Away f₀, IsUnit (tensorLoc ρ f₀ hu g₁) ∧
      ∀ y : k ⊗[k] R₂, ∃ (x : Localization.Away f₀) (n : ℕ),
        y * (tensorLoc ρ f₀ hu g₁) ^ n = tensorLoc ρ f₀ hu x := by
  set g₁ : Localization.Away f₀ := algebraMap _ _ ((Algebra.TensorProduct.lid k R₁).symm s) with hg₁
  have hρ : tensorLoc ρ f₀ hu g₁ = (Algebra.TensorProduct.lid k R₂).symm (ρ s) := by
    rw [hg₁, tensorLoc_algebraMap]
    apply (Algebra.TensorProduct.lid k R₂).injective
    rw [lid_tensorMapK]; simp
  refine ⟨g₁, hρ ▸ hs.map _, fun y => ?_⟩
  obtain ⟨x, n, h⟩ := hsurj (Algebra.TensorProduct.lid k R₂ y)
  refine ⟨algebraMap _ _ ((Algebra.TensorProduct.lid k R₁).symm x), n, ?_⟩
  rw [hρ, tensorLoc_algebraMap]
  apply (Algebra.TensorProduct.lid k R₂).injective
  rw [map_mul, map_pow, lid_tensorMapK]
  simpa using h


/-- **Transport of a maximal pair along a localisation.**  Let `ρ : R₁ → R₂` be a localisation at `s`
(injective, `ρ s` a unit, every element of `R₂` is `ρ x / (ρ s)^n`), `D : J₂ ≅ ρ^* J₁`,
and `(B, τ)` a maximal constant pair of `J₁` over `(k ⊗ R₁)_{f₀}`, where `f₀` becomes a unit in
`k ⊗ R₂`.  Then `B` carries a maximal constant pair of `J̄₂` over `k ⊗ R₂`. -/
theorem exists_isMaxBar_of_baseData [IsDomain (k ⊗[k] R₁)] [IsDomain (k ⊗[k] R₂)]
    (ρ : R₁ →ₐ[k] R₂) (hρ : Function.Injective ρ) (s : R₁) (hs : IsUnit (ρ s))
    (hsurj : ∀ y : R₂, ∃ (x : R₁) (n : ℕ), y * (ρ s) ^ n = ρ x)
    {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁] [IsCommMonObj J₁] [IsAbelianScheme J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂)
    (f₀ : k ⊗[k] R₁) (hf₀ : f₀ ≠ 0) (hu : IsUnit (tensorMapK ρ f₀))
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B]
    (τ : (baseChangeFun k (Localization.Away f₀)).obj B ⟶ Jloc f₀ (G.Jbar (k := k) k J₁))
    (hτ : IsMaxConstantPair' (Jloc f₀ (G.Jbar (k := k) k J₁)) B τ) :
    ∃ τ' : (baseChangeFun k (k ⊗[k] R₂)).obj B ⟶ G.Jbar (k := k) k J₂, IsMaxBar (k := k) J₂ B τ' := by
  classical
  haveI : IsDomain (Localization.Away f₀) := isDomain_away (R := k ⊗[k] R₁) hf₀
  haveI : IsCommMonObj (G.Jbar (k := k) k J₁) := pullback_isCommMonObj _ J₁
  haveI : IsAbelianScheme (G.Jbar (k := k) k J₁) := isAbelianScheme_pullback _ J₁
  haveI := isAbelianScheme_Jloc f₀ (G.Jbar (k := k) k J₁)
  letI := Jloc.grp f₀ (G.Jbar (k := k) k J₁)
  obtain ⟨g₁, hg₁, hsurj'⟩ := tensorLoc_surj ρ s hs hsurj f₀ hu
  have hinj := tensorLoc_injective ρ hρ f₀ hf₀ hu
  -- base data `Jloc f₀ J̄₁ → J̄₂`
  let σ : R₁ →ₐ[k] Localization.Away f₀ :=
    (IsScalarTower.toAlgHom k (k ⊗[k] R₁) (Localization.Away f₀)).comp
      (Algebra.TensorProduct.includeRight : R₁ →ₐ[k] k ⊗[k] R₁)
  let D1 : BaseData (Algebra.TensorProduct.includeRight : R₁ →ₐ[k] k ⊗[k] R₁) J₁
      (G.Jbar (k := k) k J₁) := ⟨Iso.refl _, (inferInstance : IsMonHom (𝟙 (G.Jbar (k := k) k J₁)))⟩
  let D2 := locBaseData (k := k) f₀ (G.Jbar (k := k) k J₁)
  let D4 : BaseData (Algebra.TensorProduct.includeRight : R₂ →ₐ[k] k ⊗[k] R₂) J₂
      (G.Jbar (k := k) k J₂) := ⟨Iso.refl _, (inferInstance : IsMonHom (𝟙 (G.Jbar (k := k) k J₂)))⟩
  haveI : IsDomain R₁ := Function.Injective.isDomain
    (Algebra.TensorProduct.lid k R₁).symm.toRingEquiv.toRingHom
    (Algebra.TensorProduct.lid k R₁).symm.injective
  haveI : IsDomain R₂ := Function.Injective.isDomain
    (Algebra.TensorProduct.lid k R₂).symm.toRingEquiv.toRingHom
    (Algebra.TensorProduct.lid k R₂).symm.injective
  have hcomp : (tensorLoc ρ f₀ hu).comp
      ((IsScalarTower.toAlgHom k (k ⊗[k] R₁) (Localization.Away f₀)).comp
        (Algebra.TensorProduct.includeRight : R₁ →ₐ[k] k ⊗[k] R₁)) =
      (Algebra.TensorProduct.includeRight : R₂ →ₐ[k] k ⊗[k] R₂).comp ρ := by
    ext x
    simp [tensorLoc_algebraMap, tensorMapK]
  obtain ⟨D13, -⟩ := BaseData.exists_cast hcomp.symm (D.comp D4)
  let Dε := (D1.comp D2).ofTower D13
  let p : CPair (Over.mk (specStruct k (Localization.Away f₀))) (Jloc f₀ (G.Jbar (k := k) k J₁)) :=
    ⟨B, τ, hτ.isConstantPair⟩
  exact ⟨(resPair (tensorLoc ρ f₀ hu) hinj Dε p).τ,
    isMaxConstantPair'_resPair (tensorLoc ρ f₀ hu) hinj g₁ hg₁ hsurj' Dε p hτ⟩

end Transport

/-- **G-a, restriction step** (sub-lemma `G-a-restrict`): a `RelJacCover` can be restricted to a smaller
basic open `Spec A_{g a} ⊆ Spec A_g`: there is another cover `X'` (same `J`) and a `k`-algebra map
`ρ : A_g → A_{g'}` which is a localisation at (the image of) `a`, together with an identification
`X'.R.J ≅ ρ^* X.R.J` of group schemes. -/
theorem RelJacCover.restrict_away [IsAlgClosed k] [CharZero k] [IsDomain A]
    [IsCommMonObj J] [IsAbelianScheme J] [Algebra.Smooth k A] [Ring.KrullDimLE 1 A]
    (X : RelJacCover k J) (a : A) (ha : a ≠ 0) :
    ∃ (X' : RelJacCover k J) (ρ : Localization.Away X.g →ₐ[k] Localization.Away X'.g),
      Function.Injective ρ ∧ IsUnit (ρ (algebraMap A _ a)) ∧
      (∀ y : Localization.Away X'.g, ∃ (x : Localization.Away X.g) (n : ℕ),
        y * (ρ (algebraMap A _ a)) ^ n = ρ x) ∧
      Nonempty (BaseData ρ X.R.J X'.R.J) :=
  X.restrict_away' a ha

/-- **G-a (maximal pair after re-charting; leaf L3).**  Given a `RelJacCover` produce another one
(same `J`) together with a maximal constant pair `(B, τ)` of `Jbar k X'.R.J` over `k ⊗ A_{g'}`,
the form needed by `glue_hfg_algClosed` / `exists_shiodaTate_data` (GRealizes.lean:119,
GGlueFinal.lean:59).

Proof.  `exists_chow_trace'` (TraceMaxMain.lean:93) applied to `Jbar k X.R.J` over the domain
`k ⊗[k] A_g ≅ A_g` gives `f₀` and a maximal pair over `(k ⊗ A_g)_{f₀}`; take `a ∈ A` with
`lid f₀ = a / g^n`, restrict the cover to `A_{g a}` (`RelJacCover.restrict_away`) and transport the
pair (`exists_isMaxBar_of_baseData`, which uses `isMaxConstantPair'_resPair`). -/
theorem RelJacCover.exists_maxPair [IsAlgClosed k] [CharZero k] [IsDomain A]
    [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] [Algebra.Smooth k A] [Ring.KrullDimLE 1 A] (X : RelJacCover k J) :
    ∃ (X' : RelJacCover k J) (B : Over (Spec (CommRingCat.of k))) (_ : GrpObj B)
      (_ : IsCommMonObj B)
      (τ : (baseChangeFun k (k ⊗[k] Localization.Away X'.g)).obj B ⟶
        G.Jbar (k := k) k X'.R.J),
      IsMaxBar (k := k) X'.R.J B τ := by
  classical
  have hdom : ∀ {R : Type u} [CommRing R] [Algebra k R] [IsDomain R], IsDomain (k ⊗[k] R) :=
    fun {R} _ _ _ => Function.Injective.isDomain
      (Algebra.TensorProduct.lid k R).toRingEquiv.toRingHom
      (Algebra.TensorProduct.lid k R).injective
  haveI : IsDomain (k ⊗[k] Localization.Away X.g) := hdom
  haveI : Algebra.FiniteType k (k ⊗[k] Localization.Away X.g) :=
    Algebra.FiniteType.equiv inferInstance (Algebra.TensorProduct.lid k _).symm
  haveI : IsCommMonObj (G.Jbar (k := k) k X.R.J) := pullback_isCommMonObj _ X.R.J
  haveI : IsAbelianScheme (G.Jbar (k := k) k X.R.J) := isAbelianScheme_pullback _ X.R.J
  obtain ⟨f₀, hf₀, B, gB, τ, hτ⟩ := exists_chow_trace' (k := k) (G.Jbar (k := k) k X.R.J)
  set f₁ : Localization.Away X.g := Algebra.TensorProduct.lid k _ f₀ with hf₁
  have hf₁0 : f₁ ≠ 0 := fun h => hf₀ ((Algebra.TensorProduct.lid k _).injective (by rw [← hf₁, h, map_zero]))
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers X.g) f₁
  have ha : a ≠ 0 := by
    rintro rfl
    apply hf₁0
    rw [← hz]; simp
  obtain ⟨X', ρ, hρ, hs, hsurj, ⟨D⟩⟩ := X.restrict_away a ha
  have hfu : IsUnit (ρ f₁) := by
    have e := IsLocalization.mk'_spec (Localization.Away X.g) a
      (⟨X.g ^ n, n, rfl⟩ : Submonoid.powers X.g)
    have hz' : IsLocalization.mk' (Localization.Away X.g) a
        (⟨X.g ^ n, n, rfl⟩ : Submonoid.powers X.g) = f₁ := hz
    rw [hz'] at e
    have e2 := congrArg ρ e
    rw [map_mul] at e2
    exact isUnit_of_mul_isUnit_left (e2 ▸ hs)
  have hu : IsUnit (tensorMapK ρ f₀) := by
    have : tensorMapK ρ f₀ = (Algebra.TensorProduct.lid k _).symm (ρ f₁) := by
      apply (Algebra.TensorProduct.lid k _).injective
      rw [lid_tensorMapK]; simp [hf₁]
    rw [this]; exact hfu.map _
  haveI : IsDomain (Localization.Away X'.g) := inferInstance
  haveI : IsDomain (k ⊗[k] Localization.Away X'.g) := hdom
  letI := Jloc.grp f₀ (G.Jbar (k := k) k X.R.J)
  obtain ⟨τ', hτ'⟩ := exists_isMaxBar_of_baseData ρ hρ _ hs hsurj D f₀ hf₀ hu B τ hτ
  haveI : AlgebraicGeometry.IsAbelianVariety k B := hτ.isConstantPair.abelianVariety
  haveI : IsCommMonObj B := isCommMonObj_of_isProper_of_geometricallyIntegral B
  exact ⟨X', B, gB, inferInstance, τ', hτ'⟩

end KLOS.Descent

end
