module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrForms
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrGaloisAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadPolyB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.PowersProofs.Stalk
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSectionPullback

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Stalk-level auxiliaries for the Galois argument on pencil surfaces

Technical stalk computations for the irreducibility-by-Galois-conjugation step of the dense pencil
argument: global sections pulled back along a morphism, membership in the zero set of a pencil
member `s₀ + r • s₁` in terms of stalk generators, compatibility of the stalk algebra structure
with stalk maps, and a root-condition description of the preimage of `pencilFormZero`.

## Main results
* `KLOS.Lsim.Dense.mem_zeroSetOf_iff_of_basis'` : zero-set membership via a stalk basis, without invertibility.
* `KLOS.Lsim.Dense.mem_zeroSetOf_resSec_add_smul` : zero-set membership for a pulled-back pencil member.
* `KLOS.Lsim.Dense.stalkMap_stalkAlg` : stalk maps are compatible with the `k`-algebra structure on stalks.
* `KLOS.Lsim.Dense.mem_preimage_pencilFormZero_iff` : stalkwise criterion for membership in the pulled-back `pencilFormZero`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace KLOS.Lsim.Dense

theorem Γgerm_resSec {W Y : Scheme.{u}} (f : W ⟶ Y) (M : Y.Modules) (s : Γ(M, ⊤)) (w : W) :
    (((Scheme.Modules.pullback f).obj M).presheaf.Γgerm w).hom (resSec f M s) =
      Stacks.Divisors.pullbackStalk f M w ((M.presheaf.Γgerm (f.base w)).hom s) := by
  have := Stacks.Divisors.pullbackStalk_germ f M w ⊤ trivial s
  exact this.symm


open Stacks.Divisors in
/-- `mem_zeroSetOf_iff_of_basis` without invertibility. -/
theorem mem_zeroSetOf_iff_of_basis' {S : Scheme.{u}} {L : S.Modules} (s : Γ(L, ⊤)) (x : S)
    (e : L.presheaf.stalk x)
    (he : IsStalkBasis L x e) (a : S.presheaf.stalk x) (ha : (L.presheaf.Γgerm x).hom s = a • e) :
    x ∈ zeroSetOf L s ↔ a ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x) := by
  have h1 : x ∈ zeroSetOf L s ↔ (L.presheaf.Γgerm x).hom s ∈ Stacks.ModuleStalk.maximalSmul L x := by
    unfold zeroSetOf
    rw [Set.mem_compl_iff, Stacks.Ample.mem_nonvanishingLocus_iff, not_not]
  rw [h1, ha, Stacks.ModuleStalk.smul_mem_maximalSmul_iff]
  have := KLOS.Lsim.PowersProofs.IsStalkBasis.notMem_maximalSmul he
  simp [this, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

open Stacks.Divisors in
theorem mem_zeroSetOf_resSec_add_smul {W Y : Scheme.{u}} (f : W ⟶ Y) (M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] (s₀ s₁ : Γ(M, ⊤)) (r : Γ(W, ⊤)) (w : W)
    (e : M.presheaf.stalk (f.base w)) (he : IsStalkBasis M (f.base w) e)
    (a b : Y.presheaf.stalk (f.base w))
    (ha : (M.presheaf.Γgerm (f.base w)).hom s₀ = a • e)
    (hb : (M.presheaf.Γgerm (f.base w)).hom s₁ = b • e) :
    w ∈ zeroSetOf ((Scheme.Modules.pullback f).obj M) (resSec f M s₀ + r • resSec f M s₁) ↔
      (f.stalkMap w).hom a + (W.presheaf.Γgerm w).hom r * (f.stalkMap w).hom b ∈
        IsLocalRing.maximalIdeal (W.presheaf.stalk w) := by
  refine mem_zeroSetOf_iff_of_basis' _ w (pullbackStalk f M w e) he.pullbackStalk _ ?_
  rw [map_add, Stacks.ModuleStalk.Γgerm_smul, Γgerm_resSec, Γgerm_resSec, ha, hb,
    pullbackStalk_smul, pullbackStalk_smul, add_smul, mul_smul]


theorem stalkMap_stalkAlg {W Y : Scheme.{u}} {k : Type u} [Field k] (f : W ⟶ Y) (gY : Y ⟶ Spec (.of k))
    (w : W) (c : k) :
    (f.stalkMap w).hom (KLOS.Lsim.stalkAlg gY (f.base w) c) =
      KLOS.Lsim.stalkAlg (f ≫ gY) w c := by
  unfold KLOS.Lsim.stalkAlg
  simp only [RingHom.comp_apply]
  rw [algebraMapΓ_comp']
  have := Scheme.Hom.germ_stalkMap f ⊤ w trivial
  have h := congrArg (fun φ => φ.hom (algebraMapΓ gY c)) this
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h


section C1

variable {Z : Scheme.{u}} {k : Type u} [Field k] (gS : Z ⟶ Spec (.of k)) (K' : Type u) [Field K']
  [Algebra k K'] (L : Z.Modules)

/-- The stalk of `bcMember` / `pencilFormZero` at a point `x'` of `Z_{K'}`, in terms of the root
conditions. -/
theorem mem_preimage_pencilFormZero_iff [IsAlgClosed K']
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L] (σ τ : Γ(L, ⊤))
    (g : MvPolynomial (Fin 2) k) (hh : g.IsHomogeneous g.totalDegree) (hg0 : g ≠ 0) (x' : bcW gS K') :
    x' ∈ bcP gS K' ⁻¹' KLOS.pencilFormZero L σ τ gS g ↔
      ∃ p ∈ {p : Option K' | IsRootPt (K' := K') g p}, x' ∈ bcMember gS K' L σ τ p := by
  obtain ⟨e, a, b, he, ha, hb⟩ := KLOS.Lsim.exists_stalkBasis_data σ τ ((bcP gS K').base x')
  set φ := ((bcP gS K').stalkMap x').hom with hφ
  set ψ : K' →+* (bcW gS K').presheaf.stalk x' := KLOS.Lsim.stalkAlg (bcQ gS K') x' with hψ
  have hcomp : φ.comp (KLOS.Lsim.stalkAlg gS ((bcP gS K').base x')) = ψ.comp (algebraMap k K') := by
    ext c
    simp only [RingHom.comp_apply]
    rw [stalkMap_stalkAlg (bcP gS K') gS x' c, hψ]
    unfold KLOS.Lsim.stalkAlg
    simp only [RingHom.comp_apply]
    rw [algebraMapΓ_bc]
  have h1 : ((bcP gS K').base x') ∈ KLOS.pencilFormZero L σ τ gS g ↔
      φ (MvPolynomial.eval₂ (KLOS.Lsim.stalkAlg gS ((bcP gS K').base x')) ![a, -b] g) ∈
        IsLocalRing.maximalIdeal ((bcW gS K').presheaf.stalk x') := by
    rw [KLOS.Lsim.mem_pencilFormZero_iff σ τ _ e he a b ha hb g _ hh]
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  have h2 : φ (MvPolynomial.eval₂ (KLOS.Lsim.stalkAlg gS ((bcP gS K').base x')) ![a, -b] g) =
      MvPolynomial.eval₂ (ψ.comp (algebraMap k K')) ![φ a, -φ b] g := by
    rw [MvPolynomial.hom_eval₂, hcomp]
    congr 1
    funext i; fin_cases i <;> simp
  have key : ∀ p : Option K', x' ∈ bcMember gS K' L σ τ p ↔ RootCond ψ (φ a) (-φ b) p := by
    intro p
    cases p with
    | none =>
      show x' ∈ zeroSetOf (bcMod gS K' L) (bcSec gS K' L τ) ↔ -φ b ∈ _
      rw [neg_mem_iff]
      refine mem_zeroSetOf_iff_of_basis' _ x' _
        (Stacks.Divisors.IsStalkBasis.pullbackStalk (p := bcP gS K') he) (φ b) ?_
      show (((Scheme.Modules.pullback (bcP gS K')).obj L).presheaf.Γgerm x').hom
        (resSec (bcP gS K') L τ) = _
      rw [Γgerm_resSec, hb, Stacks.Divisors.pullbackStalk_smul]
    | some u =>
      show x' ∈ zeroSetOf (bcMod gS K' L) (bcSec gS K' L σ +
        algebraMapΓ (bcQ gS K') u • bcSec gS K' L τ) ↔ φ a - ψ u * -φ b ∈ _
      have := mem_zeroSetOf_resSec_add_smul (bcP gS K') L σ τ (algebraMapΓ (bcQ gS K') u) x' e he a b ha hb
      refine this.trans ?_
      rw [mul_neg, sub_neg_eq_add]
      rfl
  show ((bcP gS K').base x') ∈ KLOS.pencilFormZero L σ τ gS g ↔ _
  rw [h1, h2]
  constructor
  · intro h
    obtain ⟨p, hp, hc⟩ := exists_rootCond ψ g hh hg0 _ _ h
    exact ⟨p, hp, (key p).2 hc⟩
  · rintro ⟨p, hp, hx⟩
    exact eval₂_mem_of_rootCond ψ g hh _ _ p hp ((key p).1 hx)

end C1

end KLOS.Lsim.Dense
end
