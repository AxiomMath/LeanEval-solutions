module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.Statements
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.RootsOfUnityDegreeTwoPicard
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PicardShrink

set_option maxSynthPendingDepth 3

/-!
# F3, step 1: `Pic(T)/ℓ ↪ H²_ét(T, μ_ℓ)` (Kummer)

On the small étale site `SmallEtale.topology B T` the Kummer connecting homomorphism
`etaleH2RootsOfUnityFromPicard : schemePicard T →+ H²(T, μ_ℓ)` has kernel exactly `ℓ • Pic T`
(`etaleH2RootsOfUnityFromPicard_eq_zero_iff`).  Together with the identification of KLOS's `Pic`
with `schemePicard` this gives `Finite H²(T, μ_ℓ) → Finite (Pic T / ℓ)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.Neron KLOS.Descent

universe t u

namespace KLOS.Descent.Lnt.F3

variable {k : Type u} [Field k]

/-- KLOS's `Pic` is `schemePicard` (additive isomorphism, via `picardGroupShrinkAddEquiv`). -/
def picEquivSchemePicard (T : Scheme.{u}) : Pic T ≃+ schemePicard T :=
  Stacks.SheafOfModules.picardGroupShrinkAddEquiv T.presheaf T.ringCatIsSheaf

theorem mem_mulRange_iff {M : Type*} [AddCommGroup M] (ℓ : ℕ) (x : M) :
    x ∈ mulRange M ℓ ↔ ∃ y, x = ℓ • y := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simp⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simp⟩

/-- **Kummer injection.** If `H²_ét(T, μ_ℓ)` is finite, then `Pic(T)/ℓ` is finite. -/
theorem finite_pic_quot_of_finite_H2 (B : BigEtaleSite.{u}) (T : Scheme.{u}) (hT : B.Contains T)
    (f : T ⟶ Spec (.of k)) (ℓ : ℕ) (hℓ : IsUnit (ℓ : k))
    [HasExt.{t} (Sheaf (SmallEtale.topology B T hT) AddCommGrpCat.{u})]
    (h : Finite (Sheaf.H.{t} (kummerSmallEtale B T hT ℓ).X₁ 2)) :
    Finite (Pic T ⧸ mulRange (Pic T) ℓ) := by
  let φ := etaleH2RootsOfUnityFromPicard k T f B hT ℓ hℓ
  let ψ : Pic T →+ Sheaf.H.{t} (kummerSmallEtale B T hT ℓ).X₁ 2 :=
    φ.comp (picEquivSchemePicard T).toAddMonoidHom
  have hψ : ∀ x, ψ x = 0 ↔ x ∈ mulRange (Pic T) ℓ := by
    intro x
    change φ (picEquivSchemePicard T x) = 0 ↔ _
    rw [etaleH2RootsOfUnityFromPicard_eq_zero_iff]
    rw [mem_mulRange_iff]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨(picEquivSchemePicard T).symm y, ?_⟩
      apply (picEquivSchemePicard T).injective
      rw [map_nsmul, AddEquiv.apply_symm_apply]
      exact hy
    · rintro ⟨y, rfl⟩
      exact ⟨picEquivSchemePicard T y, map_nsmul (picEquivSchemePicard T) ℓ y⟩
  let ψ' : Pic T →ₗ[ℤ] Sheaf.H.{t} (kummerSmallEtale B T hT ℓ).X₁ 2 := ψ.toIntLinearMap
  have hle : mulRange (Pic T) ℓ ≤ LinearMap.ker ψ' := fun x hx => (hψ x).2 hx
  have hinj : Function.Injective ((mulRange (Pic T) ℓ).liftQ ψ' hle) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]
    intro x hx
    exact (hψ x).1 hx
  exact Finite.of_injective _ hinj
