module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueN1Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.Ample

set_option maxSynthPendingDepth 3

/-!
# Glue, node N1: an ample invertible sheaf on the regular model, and `Pic^τ ≤ P0`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron Stacks.SheafOfModules
open KLOS.Neron.Spec (PtsAt VanishesAt Sections picDegZero EssFT)

open KLOS.Descent.Lnt (GSetting)
open KLOS.Neron.Spec.G
open KLOS.Descent.Glue

universe u

namespace KLOS.Descent.G.Glue

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {h : GSetting k Cb U T cb j π} {K : Type u} [Field K] [Algebra k K]

/-- A regular projective surface carries an ample invertible sheaf. -/
theorem exists_ample_invertible' (M : KModel h K) :
    ∃ (H : M.S.Modules) (_ : SheafOfModules.IsInvertible M.S.presheaf M.S.ringCatSheaf.2 H),
      Scheme.Modules.IsAmple M.S H := by
  obtain ⟨A, hA, hAa⟩ := Scheme.Modules.exists_isAmple_of_isAffine (Spec (.of K))
  have hMa' : Stacks.Ample.IsAmple (Spec (.of K)) A :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ A).mp hAa
  obtain ⟨L, hL, hLa⟩ := exists_isAmple_of_isProjectiveMorphism (X := M.S) M.fS A hMa'
    (isProjectiveMorphism_of_isProjectiveHom M.projective)
  exact ⟨L, hL, (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ L).mpr hLa⟩

variable {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] {c : Chart (j ≫ cb) Ab}
  {J : Over (Spec (CommRingCat.of Ab))} [GrpObj J]

/-- Restrictions of numerically trivial classes have fibre degree `0` over `Ā`. -/
theorem restr_mem_famDegZero [IsAlgClosed K] [IsDomain (K ⊗[k] Ab)]
    (M : KModel h K) (y : Lnt.Pic M.S) (hy : y ∈ Lnt.numTrivSubgroup M.fS M.dim) :
    pullbackPicardHom (toBaseChange (π := π) c K (incA (Ab := Ab) K) (algebraMap K _)
        (incA_compat (k := k) (Ab := Ab) K)) (M.restr y) ∈ famDegZero c π (incA (Ab := Ab) K) := by
  haveI : PreconnectedSpace (Spec (CommRingCat.of (K ⊗[k] Ab))) :=
    preconnected_spec_of_isDomain _
  haveI : Algebra.FiniteType K (K ⊗[k] Ab) := inferInstance
  obtain ⟨u⟩ := exists_algHom_of_finiteType K (K ⊗[k] Ab)
  have hθ : (RingHom.id K).comp (algebraMap k K) =
      (u.toRingHom.comp (incA (Ab := Ab) K)).comp (algebraMap k (Ab)) := by
    rw [RingHom.comp_assoc, ← incA_compat (k := k) (Ab := Ab) K]
    ext x
    have := u.commutes (algebraMap k K x)
    simpa [Algebra.TensorProduct.algebraMap_apply] using this.symm
  refine mem_famDegZero_of_connected h c (incA (Ab := Ab) K) _ u.toRingHom
    (u.toRingHom.comp (incA (Ab := Ab) K)) rfl ?_
  have e : fibreMap' c π (incA (Ab := Ab) K) u.toRingHom (u.toRingHom.comp (incA (Ab := Ab) K)) rfl ≫
      toBaseChange (π := π) c K (incA (Ab := Ab) K) (algebraMap K _) (incA_compat (k := k) (Ab := Ab) K) =
      toBaseChange (π := π) c K (u.toRingHom.comp (incA (Ab := Ab) K)) (RingHom.id K) hθ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, toBaseChange_fst, fibreMap'_fst]
    · simp only [Category.assoc, toBaseChange_snd, fibreMap'_snd_assoc]
      have key : CommRingCat.ofHom (algebraMap K (K ⊗[k] Ab)) ≫
          CommRingCat.ofHom u.toRingHom = CommRingCat.ofHom (RingHom.id K) :=
        CommRingCat.hom_ext (RingHom.ext fun x => u.commutes x)
      rw [← Spec.map_comp, key]
  have h2 := pullback_restr_mem_picDegZero (π := π) c M _ hθ y hy
  rw [← e] at h2
  rwa [pullbackPicardHom_comp_apply] at h2

/-- `Pic^τ(T_K)` consists of degree-`0` classes; with `D.Realizes` these lie in `D.P0`. -/
theorem picTau_le_P0_of_realizes [IsAlgClosed K] [CharZero K]
    [IsDomain (K ⊗[k] Ab)] (M : KModel h K)
    (D : RelJacobianK h c J K) (hD : D.Realizes) : PicTau M ≤ D.P0 := by
  rintro _ ⟨y, hy, rfl⟩
  let 𝓛 : (famScheme (j := j) (cb := cb) K K π).picardGroup :=
    pullbackPicardHom (pullback.fst _ _) (M.restr y)
  have hs : ∀ ρ : K →ₐ[K] K, pullbackPicardHom (sliceAt (j := j) (cb := cb) K K π ρ) 𝓛 = M.restr y := by
    intro ρ
    rw [← pullbackPicardHom_comp_apply, sliceAt_fst, pullbackPicardHom_id]
    rfl
  have hdeg := famMap_mem_famDegZero (π := π) c K K h 𝓛 (fun ρ => by
    rw [hs]; exact restr_mem_famDegZero (π := π) (c := c) M y hy)
  obtain ⟨ψ, hψ⟩ := hD K 𝓛 hdeg {AlgHom.id K K}
  obtain ⟨hx, -⟩ := hψ _ (Finset.mem_singleton_self _)
  rwa [hs] at hx

theorem exists_numMap_of_realizes [IsAlgClosed K] [CharZero K]
    [IsDomain (K ⊗[k] Ab)] (M : KModel h K) (D : RelJacobianK h c J K) (hD : D.Realizes) :
    ∃ (Q : Type (u + 1)) (_ : AddCommGroup Q) (_ : AddGroup.FG Q) (_ : NoZeroSMulDivisors ℤ Q)
      (Ψ : (baseChangeK (j ≫ cb) π K).picardGroup →+ Q) (e : ℕ),
      0 < e ∧ PicTau M ≤ Ψ.ker ∧ (∀ x, Ψ x = 0 → e • x ∈ PicTau M) ∧ PicTau M ≤ D.P0 := by
  obtain ⟨Q, a, b, c', Ψ, e, he, h1, h2⟩ := exists_numMap' M
  exact ⟨Q, a, b, c', Ψ, e, he, h1, h2, picTau_le_P0_of_realizes M D hD⟩

end KLOS.Descent.G.Glue
end
