module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Vanish
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Sigma
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Base

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Gluing between the surface pencil and the curves `ciSet (consSec …)` on `X`

* `resSec` is additive and compatible with the `k`-scalar action;
* `zeroSetOf (ι^*M) (ι^*s) = ι⁻¹ (zeroSetOf M s)`;
* `ciSet (curveFam A m₁ m') (consSec A m₁ m' σ s') = zeroSetOf (A^{m₁}) σ ∩ ciSet m' s'`;
* `ι '' zeroSetOf (ι^* A^{m₁}) (ι^* σ) = ciSet (curveFam …) (consSec … σ s')` for a model `ι`;
* the pencil on `X` restricts to the pencil on the surface.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

theorem resSec_add {W X : Scheme.{u}} (ι : W ⟶ X) (M : X.Modules) (s t : Γ(M, ⊤)) :
    resSec ι M (s + t) = resSec ι M s + resSec ι M t := by
  have h := fun a => Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection ι M a
  have e : ∀ a, resSec ι M a = AlgebraicGeometry.pullbackGlobalSections ι M a := fun a => (h a).symm
  rw [e, e, e]
  exact map_add (ConcreteCategory.hom (AlgebraicGeometry.pullbackGlobalSections ι M)) s t

theorem resSec_algebraMap_smul {X Zs : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (ι : Zs ⟶ X) (M : X.Modules) (u : k) (s : Γ(M, ⊤)) :
    resSec ι M (algebraMapΓ f u • s) = algebraMapΓ (ι ≫ f) u • resSec ι M s := by
  rw [KLOS.Lsim.resSec_smul]
  congr 1

theorem zeroSetOf_resSec {W X : Scheme.{u}} (ι : W ⟶ X) (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (s : Γ(M, ⊤)) :
    zeroSetOf ((Scheme.Modules.pullback ι).obj M) (resSec ι M s) = ι ⁻¹' zeroSetOf M s := by
  unfold zeroSetOf
  rw [← KLOS.Serre.preimage_nv_resSec]
  rfl

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem ciSet_curveFam_cons (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] {c : ℕ} (m₁ : ℕ) (m' : Fin c → ℕ)
    (σ : Γ(tpow X A m₁, ⊤)) (s' : ∀ j, Γ(tpow X A (m' j), ⊤)) :
    ciSet (curveFam A m₁ m') (consSec A m₁ m' σ s') =
      zeroSetOf (tpow X A m₁) σ ∩ ciSet (fun j : Fin c => tpow X A (m' j)) s' := by
  ext x
  simp only [ciSet, Set.mem_iInter, Set.mem_inter_iff]
  rw [Fin.forall_fin_succ]
  exact Iff.rfl

theorem image_zeroSetOf_resSec (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] {c : ℕ} (m₁ : ℕ) (m' : Fin c → ℕ)
    (σ : Γ(tpow X A m₁, ⊤)) (s' : ∀ j, Γ(tpow X A (m' j), ⊤))
    {Zs : Scheme.{u}} (ι : Zs ⟶ X)
    (hrange : Set.range ι = ciSet (fun j : Fin c => tpow X A (m' j)) s') :
    ι '' zeroSetOf (resMod ι A m₁) (resSec ι (tpow X A m₁) σ) =
      ciSet (curveFam A m₁ m') (consSec A m₁ m' σ s') := by
  rw [ciSet_curveFam_cons, zeroSetOf_resSec, Set.image_preimage_eq_inter_range, hrange]

/-- The member of the pencil on `X` restricts to the member of the pencil on the surface. -/
theorem resSec_pencil {Zs : Scheme.{u}} (f : X ⟶ Spec (.of k)) (ι : Zs ⟶ X) (M : X.Modules)
    (σ τ : Γ(M, ⊤)) (u : k) :
    resSec ι M (σ + algebraMapΓ f u • τ) =
      KLOS.pencilSec ((Scheme.Modules.pullback ι).obj M) (resSec ι M σ) (resSec ι M τ) u (ι ≫ f) := by
  rw [resSec_add, resSec_algebraMap_smul]
  rfl

theorem range_zeroScheme_subschemeι {S : Scheme.{u}} (L : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (s : Γ(L, ⊤)) :
    Set.range (Stacks.Chow.zeroSchemeOfSection S L s).subschemeι = zeroSetOf L s := by
  rw [zeroSetOf_eq_supportSet']
  ext x
  rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
  exact Iff.of_eq (congrArg (x ∈ ·) (Stacks.Chow.zeroSchemeOfSection S L s).range_subschemeι)

end KLOS.Lsim.Dense

end
