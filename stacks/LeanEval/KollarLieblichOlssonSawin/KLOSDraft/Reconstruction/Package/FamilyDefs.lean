module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge
public import StacksFrontier.AlgebraicGeometry.Picard.AbelMapZeroSchemeFamily
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic

set_option maxSynthPendingDepth 3

/-!
# Zero schemes of linear combinations of pulled-back sections

For `w : W ⟶ X`, sections `b i` of an invertible module `M` on `X` and coefficients `c i ∈ Γ(W, 𝒪_W)`,
`KLOS.Family.secOf` is the section `Σ cᵢ • w^* bᵢ` of `w^* M`.  Its zero scheme is compatible with
pulling back along `v : W' ⟶ W` (`zeroScheme_comap_secOf`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Family

variable {X : Scheme.{u}} (M : X.Modules)
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]

/-- The section `Σ cᵢ • w^* bᵢ` of `w^* M`. -/
def secOf {W : Scheme.{u}} (w : W ⟶ X) {n : ℕ} (b : Fin n → Γ(M, ⊤)) (c : Fin n → Γ(W, ⊤)) :
    Γ((Scheme.Modules.pullback w).obj M, ⊤) :=
  ∑ i, c i • pullbackGlobalSections w M (b i)

/-- Pulling back `secOf w b c` along `v : W' ⟶ W` gives, under the comparison isomorphism
`v^* w^* M ≅ (v ≫ w)^* M`, the section `secOf (v ≫ w) b (v^♯ c)`. -/
theorem pullbackComp_pullbackGlobalSections_secOf {W W' : Scheme.{u}} (w : W ⟶ X) (v : W' ⟶ W)
    {n : ℕ} (b : Fin n → Γ(M, ⊤)) (c : Fin n → Γ(W, ⊤)) :
    ((Scheme.Modules.pullbackComp v w).hom.app M).app ⊤
      (pullbackGlobalSections v ((Scheme.Modules.pullback w).obj M) (secOf M w b c)) =
      secOf M (v ≫ w) b (fun i => v.appTop (c i)) := by
  unfold secOf
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SectionsEqualizer.pullbackGlobalSections_smul]
  have hsm : ∀ (N N' : W'.Modules) (φ : N ⟶ N') (r : Γ(W', ⊤)) (x : Γ(N, ⊤)),
      φ.app ⊤ (r • x) = r • φ.app ⊤ x := fun N N' φ r x => (φ.val.app (Opposite.op ⊤)).hom.map_smul r x
  rw [hsm, SectionsEqualizer.pullbackGlobalSections_comp]

/-- The zero scheme of `secOf` is compatible with base change. -/
theorem zeroScheme_comap_secOf {W W' : Scheme.{u}} (w : W ⟶ X) (v : W' ⟶ W)
    {n : ℕ} (b : Fin n → Γ(M, ⊤)) (c : Fin n → Γ(W, ⊤)) :
    (zeroScheme W ((Scheme.Modules.pullback w).obj M) (secOf M w b c)).comap v =
      zeroScheme W' ((Scheme.Modules.pullback (v ≫ w)).obj M)
        (secOf M (v ≫ w) b (fun i => v.appTop (c i))) := by
  rw [← Stacks.Divisors.zeroScheme_pullback v]
  exact zeroScheme_eq_of_iso ((Scheme.Modules.pullbackComp v w).app M)
    (pullbackComp_pullbackGlobalSections_secOf M w v b c)

/-- `zeroScheme_comap_secOf` along an equality `v ≫ w = w'`. -/
theorem zeroScheme_comap_secOf' {W W' : Scheme.{u}} (w : W ⟶ X) (v : W' ⟶ W) (w' : W' ⟶ X)
    (hvw : v ≫ w = w') {n : ℕ} (b : Fin n → Γ(M, ⊤)) (c : Fin n → Γ(W, ⊤)) :
    (zeroScheme W ((Scheme.Modules.pullback w).obj M) (secOf M w b c)).comap v =
      zeroScheme W' ((Scheme.Modules.pullback w').obj M)
        (secOf M w' b (fun i => v.appTop (c i))) := by
  subst hvw
  exact zeroScheme_comap_secOf M w v b c

/-- Over the identity, `secOf` is the pullback of the corresponding linear combination, so its zero
scheme is that of the combination. -/
theorem zeroScheme_secOf_id {n : ℕ} (b : Fin n → Γ(M, ⊤)) (c : Fin n → Γ(X, ⊤)) :
    zeroScheme X ((Scheme.Modules.pullback (𝟙 X)).obj M) (secOf M (𝟙 X) b c) =
      zeroScheme X M (∑ i, c i • b i) := by
  have h1 : secOf M (𝟙 X) b c = pullbackGlobalSections (𝟙 X) M (∑ i, c i • b i) := by
    unfold secOf
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SectionsEqualizer.pullbackGlobalSections_smul]
    rfl
  rw [h1]
  exact (Stacks.Divisors.zeroScheme_pullback (𝟙 X) M _).trans (Scheme.IdealSheafData.comap_id _)

/-- `Stacks.Divisors.zeroScheme_pullback`, stated with `AlgebraicGeometry.zeroScheme` so that it can
be used for rewriting. -/
theorem zeroScheme_pullback' {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L] (s : Γ(L, ⊤)) :
    zeroScheme Y' ((Scheme.Modules.pullback f).obj L) (pullbackGlobalSections f L s) =
      (zeroScheme Y L s).comap f :=
  Stacks.Divisors.zeroScheme_pullback f L s

section Indep
variable {X : Scheme.{u}} {κ : Type u} [Field κ]

/-- The structure map `κ → Γ(X, 𝒪_X)`. -/
def algOf (g : X ⟶ Spec (.of κ)) : κ →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of κ)).inv ≫ g.appTop).hom

variable (g : X ⟶ Spec (.of κ)) (M : X.Modules)
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] in

/-- The sections `b` are linearly independent over `κ`. -/
def IndepSections {n : ℕ} (b : Fin n → Γ(M, ⊤)) : Prop :=
  ∀ c : Fin n → κ, ∑ i, algOf g (c i) • b i = 0 → c = 0

end Indep

end KLOS.Family

end
