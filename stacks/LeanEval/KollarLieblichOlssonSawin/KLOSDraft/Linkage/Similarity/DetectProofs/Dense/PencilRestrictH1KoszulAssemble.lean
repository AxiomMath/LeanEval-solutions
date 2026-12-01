module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulE
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulSheaf
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulShape
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulFrame
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulReg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Restrict
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSectionKoszul.ZeroSection

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The Koszul filtration: the sheaf-level Koszul complex of `s'`, assembled from local leaves
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits ZeroObject
open AlgebraicGeometry.Scheme.Modules

universe u

namespace KLOS.Lsim.Dense

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
  {c : ℕ} (m' : Fin c → ℕ) (s' : ∀ j, Γ(tpow X A (m' j), ⊤))

variable {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
  [IsClosedImmersion ι]

/-- **The sheaf-level Koszul complex of `s'`** (assembled from leaves C, D, E1, E2 and the
stalkwise criterion `koszulChainComplex_exactAt_succ_of_forall` of `StacksDraft`). -/
theorem koszul_complex_exists (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) 
    (hc : c + 2 = n) 
    (xs : Finset (CodimOne X)) 
    (hι : CIWit f ι A m' s' xs) :
    ∃ (K : ℕ → X.Modules) (d : ∀ q, K (q + 1) ⟶ K q) (hdd : ∀ q, d (q + 1) ≫ d q = 0),
      (∀ q, (ShortComplex.mk (d (q + 1)) (d q) (hdd q)).Exact) ∧
      IsZero (K (c + 1)) ∧
      Nonempty (Abelian.image (d 0) ≅ Stacks.ClosedImmersion.idealSheaf ι.toLRSHom.toShHom) ∧
      ∀ p : ℕ, 1 ≤ p → p ≤ c → ∀ m : ℕ, ∑ j, m' j ≤ m →
        Nonempty (twT X A (K p) m ≅ ⨁ fun J : {J : Finset (Fin c) // J.card = p} =>
            twT X A (SheafOfModules.unit X.ringCatSheaf) (m - ∑ j ∈ J.1, m' j)) := by
  set ℰ := kE A m' with hℰ
  set φ := kφ A m' s' with hφ
  have hframe := kE_frame A m' s' ι hι.ker_eq
  have h : ∀ x : X, ∃ (W : X.Opens) (_ : IsAffineOpen W) (hxW : x ∈ W) (g : Fin c → Γ(X, W))
      (b : Module.Basis (Fin c) ↑(TopCat.Presheaf.stalk X.sheaf.obj x)
        ↑(TopCat.Presheaf.stalk ℰ.val.presheaf x)),
      RingHom.ker (ι.app W).hom = Ideal.span (Set.range g) ∧
        ∀ j, koszulStalkDual φ x (b j) = X.presheaf.germ W x hxW (g j) := fun x => by
    obtain ⟨W, hW, hxW, g, b, h1, h2, -⟩ := hframe x
    exact ⟨W, hW, hxW, g, b, h1, h2⟩
  have hH := Stacks.ProjectiveCompletion.germ_unitToPushforwardUnit_eq_zero_iff_mem_range ι φ h
  have hA : ∀ x : X, (∃ e, koszulStalkDual φ x e = 1) ∨
      ∃ b : Module.Basis (Fin c) ↑(TopCat.Presheaf.stalk X.sheaf.obj x)
          ↑(TopCat.Presheaf.stalk ℰ.val.presheaf x),
        Koszul.IsKoszulRegular fun j => koszulStalkDual φ x (b j) := by
    intro x
    obtain ⟨W, hW, hxW, g, b, h1, h2, h3⟩ := hframe x
    by_cases hu : ∃ j, IsUnit (X.presheaf.germ W x hxW (g j))
    · obtain ⟨j, hj⟩ := hu
      left
      let r : ↑(TopCat.Presheaf.stalk X.sheaf.obj x) :=
        ((hj.unit⁻¹ : (X.presheaf.stalk x)ˣ) : X.presheaf.stalk x)
      refine ⟨r • b j, ?_⟩
      have := (koszulStalkDual φ x).map_smul r (b j)
      rw [this, h2 j]
      exact hj.val_inv_mul
    · right
      push Not at hu
      have hz : x ∈ Set.range ι := by
        rw [hι.range_eq]
        refine Set.mem_iInter.2 fun j => ?_
        intro hx
        exact hu j ((h3 j).2 hx)
      obtain ⟨z, rfl⟩ := hz
      refine ⟨b, ?_⟩
      have := kE_regular_at A m' s' ι hX n hn hc xs hι z hW hxW g h1 fun j =>
        (IsLocalRing.mem_maximalIdeal _).2 (hu j)
      have hfun : (fun j => koszulStalkDual φ (ι z) (b j)) =
          fun j => X.presheaf.germ W (ι z) hxW (g j) := funext h2
      rw [hfun]
      exact this
  have hex := koszul_exact_sc ℰ φ (koszulChainComplex_exactAt_succ_of_forall φ hA)
  refine ⟨fun q => (koszulChainComplex ℰ φ).X q, fun q => (koszulChainComplex ℰ φ).d (q + 1) q,
    fun q => (koszulChainComplex ℰ φ).d_comp_d _ _ _, hex, ?_, ?_, ?_⟩
  · exact kE_extPower_succ_isZero A m'
  · have := koszul_image_iso_idealSheaf ℰ φ ι hH
    rwa [← koszulChainComplex_d] at this
  · intro p hp1 hpc m hm
    exact kE_shape A m' p hp1 hpc m hm

end KLOS.Lsim.Dense

end
