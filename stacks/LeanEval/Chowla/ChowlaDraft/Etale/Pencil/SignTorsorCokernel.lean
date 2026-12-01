module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.SignTorsorAlgebra
public import LeanEval.Chowla.ChowlaDraft.Etale.StalkCokernelImage

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# `cokernel.desc` into the image of an idempotent: the sign-torsor criterion

Abstract abelian-group form of the stalk computation of `coordKummerMap` (and its `I`-analogue):
if `B ≃+ (Z → M)`, `E ≃+ (Y → M)` identify `P : B ⟶ E` with `Φ` and the idempotent `eE` of `E` with
the idempotent `e = ∏ h • (1 - sᵢ^*)` of the sign torsor, and `U : A ⟶ B` has image the constants,
then `cokernel.desc U P'` is an isomorphism onto `image eE` (`P' ≫ image.ι = P`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ChowlaDraft.Pencil.SignTorsor

namespace SignTorsorData

variable {Y Z ι : Type*} [Fintype ι] (D : SignTorsorData Y Z ι) {Λ M : Type*} [CommRing Λ] [AddCommGroup M]
  [Module Λ M]

/-- The idempotent `∏_{i ∈ L} h • (1 - sᵢ^*)` for an arbitrary list `L` of indices. -/
noncomputable def eL (h : Λ) (L : List ι) : Module.End Λ (Y → M) :=
  (L.map (D.factor (M := M) h)).prod

theorem eL_mem (h : Λ) (L : List ι) (hL : ∀ i, i ∈ L) (F : Y → M) : D.eL h L F ∈ D.antiInv M := by
  intro j y
  exact congrFun (D.sPull_prod (M := M) h j L (hL j) F) y

theorem eL_apply_of_mem {h : Λ} (hh : 2 * h = 1) (L : List ι) {F : Y → M}
    (hF : F ∈ D.antiInv M) : D.eL h L F = F := D.prod_fix hh hF L

end SignTorsorData

end ChowlaDraft.Pencil.SignTorsor

universe w

namespace ChowlaDraft.Pencil

open SignTorsor

/-- **Sign-torsor criterion for `cokernel.desc` into an image.** Let `D` be a sign torsor
`Y → Z`, `2 * h = 1` in `Λ`.  Let `U : A ⟶ B`, `P' : B ⟶ image eE` with `U ≫ P' = 0`, and suppose
`ΦB : B ≃ (Z → M)`, `ΨE : E ≃ (Y → M)` (bijections, `ΨE 0 = 0`) are such that `U` has image the
constants, `eE` corresponds to `e = ∏ᵢ∈L h • (1 - sᵢ^*)` (`L` containing every index) and
`P' ≫ image.ι` to `Φ`.  Then `cokernel.desc U P'` is an isomorphism.  Used for the stalks of
`coordKummerMap` (`CoordTorusStalk.lean`) and its `I`-analogue. -/
theorem isIso_cokernel_desc_of_signTorsor {Y Z ι : Type*} [Fintype ι] (D : SignTorsorData Y Z ι)
    {Λ M : Type*} [CommRing Λ] [AddCommGroup M] [Module Λ M] {h : Λ} (hh : 2 * h = 1)
    (L : List ι) (hL : ∀ i, i ∈ L)
    {A B E : AddCommGrpCat.{w}} (U : A ⟶ B) (eE : E ⟶ E) (heE : eE ≫ eE = eE)
    (P' : B ⟶ Abelian.image eE) (hUP : U ≫ P' = 0)
    (ΦB : B → (Z → M)) (hΦB : Function.Bijective ΦB) (ΨE : E → (Y → M))
    (hΨE : Function.Bijective ΨE) (hΨ0 : ΨE 0 = 0)
    (hU : ∀ m : M, ∃ a : A, ΦB (U.hom a) = fun _ => m)
    (hP : ∀ b, ΨE ((Abelian.image.ι eE).hom (P'.hom b)) = D.Phi M (ΦB b))
    (he : ∀ a, ΨE (eE.hom a) = D.eL h L (ΨE a)) :
    IsIso (cokernel.desc U P' hUP) := by
  classical
  replace hU : ∀ m : M, ∃ a : A, ΦB (U a) = fun _ => m := hU
  replace hP : ∀ b, ΨE (Abelian.image.ι eE (P' b)) = D.Phi M (ΦB b) := hP
  replace he : ∀ a, ΨE (eE a) = D.eL h L (ΨE a) := he
  set f := cokernel.desc U P' hUP with hf
  have hsurj : Function.Surjective (cokernel.π U) :=
    (AddCommGrpCat.epi_iff_surjective _).1 inferInstance
  have hg : ∀ b, (f ≫ Abelian.image.ι eE) (cokernel.π U b) = Abelian.image.ι eE (P' b) := by
    intro b
    have := cokernel.π_desc U P' hUP
    rw [← ConcreteCategory.comp_apply, ← Category.assoc, this]
    rfl
  have hcond : ∀ a, cokernel.π U (U a) = 0 := by
    intro a
    have := cokernel.condition U
    rw [← ConcreteCategory.comp_apply, this]; rfl
  have hinjΦ : Function.Injective ΦB := hΦB.1
  -- e fixes the image
  have hfix : ∀ b, eE (Abelian.image.ι eE (P' b)) = Abelian.image.ι eE (P' b) := by
    intro b
    apply hΨE.1
    rw [he, hP, D.eL_apply_of_mem hh L (D.Phi_mem_antiInv _)]
  rw [isIso_iff_injective_range_eq_fixedPoints eE heE f]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨b, rfl⟩ := hsurj c
    rw [hg] at hc
    have h1 : D.Phi M (ΦB b) = 0 := by rw [← hP, hc, hΨ0]
    have h2 : ΦB b ∈ (D.Phi M).ker := h1
    rw [D.ker_phi, SignTorsorData.mem_constSubgroup] at h2
    obtain ⟨m, hm⟩ := h2
    obtain ⟨a, ha⟩ := hU m
    have : b = U a := hinjΦ (hm.trans ha.symm)
    rw [this, hcond]
  · ext a
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨b, rfl⟩ := hsurj c
      show eE _ = _
      rw [hg]; exact hfix b
    · intro ha
      have ha' : ΨE a ∈ D.antiInv M := by
        have : ΨE a = D.eL h L (ΨE a) := by rw [← he, ha]
        rw [this]; exact D.eL_mem h L hL _
      rw [← D.range_phi] at ha'
      obtain ⟨F, hF⟩ := ha'
      obtain ⟨b, rfl⟩ := hΦB.2 F
      refine ⟨cokernel.π U b, ?_⟩
      apply hΨE.1
      rw [hg, hP]; exact hF

end ChowlaDraft.Pencil
