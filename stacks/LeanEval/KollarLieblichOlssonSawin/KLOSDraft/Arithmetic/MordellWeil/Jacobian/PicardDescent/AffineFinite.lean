module

public import StacksFrontier.AlgebraicGeometry.QuasiProjective.Basic
public import StacksFrontier.AlgebraicGeometry.RelativelyAmple.AffineBase
public import StacksFrontier.AlgebraicGeometry.AmpleAffineAvoidance.AmpleFiniteSet
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# Finite sets of points of a quasi-projective scheme over a field

-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Jacobian.PicDescent

/-- **Stacks 01ZY (3)** for a quasi-projective scheme over a field (or any one-point affine
base): a finite set of points lies in an affine open. -/
theorem exists_isAffineOpen_of_isQuasiProjective {X S : Scheme.{u}} [IsAffine S] [Subsingleton S]
    (f : X ⟶ S) (hf : IsQuasiProjective f) {E : Set X} (hE : E.Finite) :
    ∃ U : X.Opens, IsAffineOpen U ∧ E ⊆ (U : Set X) := by
  obtain ⟨L, hL, hrel⟩ := hf.exists_isRelativelyAmple
  letI := hL
  have h1 := Scheme.Modules.isAmple_of_isRelativelyAmple f L hrel
  have h2 := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 h1
  exact Stacks.AmpleAffineAvoidance.exists_affineOpen_containing_finite_of_ample L h2 hE

/-- If a scheme is covered by pairwise disjoint opens in each of which every finite set lies in a
smaller affine open, then every finite set of points lies in an affine open (a finite disjoint
union of affine opens is affine). -/
theorem exists_isAffineOpen_forall_mem_of_disjoint_cover {P : Scheme.{u}} {ι : Type*}
    (D : ι → P.Opens) (hdisj : Pairwise (Function.onFun Disjoint D))
    (hcov : ∀ x : P, ∃ i, x ∈ D i)
    (hloc : ∀ i, ∀ E : Set P, E.Finite → E ⊆ (D i : Set P) →
      ∃ U : P.Opens, IsAffineOpen U ∧ U ≤ D i ∧ E ⊆ (U : Set P))
    {n : ℕ} (v : Fin n → P) :
    ∃ U : P.Opens, IsAffineOpen U ∧ ∀ i, v i ∈ U := by
  choose deg hdeg using fun j => hcov (v j)
  let S : Set ι := Set.range deg
  haveI : Finite S := Set.finite_range deg
  have hU : ∀ d : S, ∃ U : P.Opens, IsAffineOpen U ∧ U ≤ D d ∧
      {x | ∃ j, deg j = d ∧ x = v j} ⊆ (U : Set P) := by
    intro d
    refine hloc d _ ?_ ?_
    · exact (Set.finite_range v).subset (by rintro x ⟨j, -, rfl⟩; exact ⟨j, rfl⟩)
    · rintro x ⟨j, hj, rfl⟩
      rw [← hj]; exact hdeg j
  choose U hUaff hUle hUsub using hU
  refine ⟨iSup U, IsAffineOpen.iSup_of_disjoint hUaff ?_, fun j => ?_⟩
  · intro a b hab
    exact (hdisj (fun h => hab (Subtype.ext h))).mono (hUle a) (hUle b)
  · exact (TopologicalSpace.Opens.mem_iSup).2 ⟨⟨deg j, j, rfl⟩, hUsub _ ⟨j, rfl, rfl⟩⟩

end KLOS.MordellWeil.Jacobian.PicDescent

end
