module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIRestrict

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Invariance of `bcRed` under isomorphisms of modules

For `e : M ≅ N` of `Z`-modules, `e.hom.app ⊤` is a `k`-linear isomorphism `Γ(M) ≃ₗ[k] Γ(N)` and the
geometrically reducible locus of a `k`-basis `b` of `Γ(M)` equals that of `e ∘ b`
(`bcRed_congr_iso`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Lsim.Dense

section

variable {Z : Scheme.{u}} {k : Type u} [Field k] (g : Z ⟶ Spec (.of k)) (K' : Type u) [Field K']
  [Algebra k K'] {M N : Z.Modules}

/-- Naturality of `bcSec` in the module. -/
theorem bcSec_iso (e : M ≅ N) (s : Γ(M, ⊤)) :
    bcSec g K' N (e.hom.app ⊤ s) =
      ((Scheme.Modules.pullback (bcP g K')).mapIso e).hom.app ⊤ (bcSec g K' M s) := by
  have h := fun (L : Z.Modules) (a : Γ(L, ⊤)) =>
    Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection (bcP g K') L a
  have h' : ∀ (L : Z.Modules) (a : Γ(L, ⊤)), bcSec g K' L a = pullbackGlobalSections (bcP g K') L a :=
    fun L a => (h L a).symm
  rw [h', h']
  exact pullbackGlobalSections_natural (bcP g K') e.hom s

/-- The isomorphism `e` is `k`-linear on global sections. -/
def isoLinearEquiv (e : M ≅ N) :
    @LinearEquiv k k _ _ (RingHom.id k) (RingHom.id k) _ _ Γ(M, ⊤) Γ(N, ⊤) _ _
      (kModule g M) (kModule g N) :=
  by
  letI := kModule g M
  letI := kModule g N
  exact
  { toFun := fun s => e.hom.app ⊤ s
    invFun := fun s => e.inv.app ⊤ s
    map_add' := fun s t => map_add (ConcreteCategory.hom (e.hom.app ⊤)) s t
    map_smul' := fun c s => (e.hom.val.app (Opposite.op ⊤)).hom.map_smul (algebraMapΓ g c) s
    left_inv := fun s => by
      refine (CategoryTheory.comp_apply (e.hom.app ⊤) (e.inv.app ⊤) s).symm.trans ?_
      rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id]; rfl
    right_inv := fun s => by
      refine (CategoryTheory.comp_apply (e.inv.app ⊤) (e.hom.app ⊤) s).symm.trans ?_
      rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id]; rfl }

/-- `bcComb` commutes with isomorphisms. -/
theorem bcComb_iso (e : M ≅ N) {J : Type} [Fintype J] (b : J → Γ(M, ⊤)) (c : J → K') :
    bcComb g K' N (fun i => e.hom.app ⊤ (b i)) c =
      ((Scheme.Modules.pullback (bcP g K')).mapIso e).hom.app ⊤ (bcComb g K' M b c) := by
  unfold bcComb
  rw [map_sum (ConcreteCategory.hom (((Scheme.Modules.pullback (bcP g K')).mapIso e).hom.app ⊤))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bcSec_iso]
  exact (((Scheme.Modules.pullback (bcP g K')).mapIso e).hom.val.app (Opposite.op ⊤)).hom.map_smul
    _ _ |>.symm

/-- **`bcRed` is invariant under isomorphisms of modules.** -/
theorem bcRed_congr_iso (e : M ≅ N) {J : Type} [Fintype J] (b : J → Γ(M, ⊤)) :
    bcRed g K' N (fun i => e.hom.app ⊤ (b i)) = bcRed g K' M b := by
  ext c
  simp only [bcRed, Set.mem_setOf_eq]
  rw [bcComb_iso]
  rw [KLOS.Ji.CIA.zeroSetOf_congr_iso']

end

end KLOS.Lsim.Dense

end
