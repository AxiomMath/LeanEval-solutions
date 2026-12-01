module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Kummer.Division.Fibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Kummer.Division.Yoneda
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowEtaleOfIsUnit

set_option maxSynthPendingDepth 3

/-!
# Node KR-S2 (a, b): `[ℓ]` on an abelian scheme is finite étale and surjective
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Neron.Spec.Division

variable {S T : Scheme.{u}} (J : Over S) [GrpObj J] (ℓ : ℕ) (g' : T ⟶ S)

/-- Base change commutes with multiplication by `ℓ`. -/
theorem pullback_map_pow :
    letI : GrpObj ((Over.pullback g').obj J) := ((Over.pullback g').mapGrp.obj (.mk J)).grp
    (Over.pullback g').map ((𝟙 J) ^ ℓ) = (𝟙 ((Over.pullback g').obj J)) ^ ℓ := by
  letI : GrpObj ((Over.pullback g').obj J) := ((Over.pullback g').mapGrp.obj (.mk J)).grp
  have := map_pow ((Over.pullback g').homMonoidHom (X := J) (M := J)) (𝟙 J) ℓ
  simpa using this

/-- On the fibre of an abelian scheme, `[ℓ]` is étale and surjective when `ℓ` is invertible. -/
theorem bc_etale_surjective [IsAbelianScheme J] (s : S)
    (hℓ : IsUnit (((ℓ : ℤ) : ℤ) : S.residueField s)) :
    Etale (bc J ((𝟙 J) ^ ℓ) (S.fromSpecResidueField s)) ∧
      Surjective (bc J ((𝟙 J) ^ ℓ) (S.fromSpecResidueField s)) := by
  letI : GrpObj ((Over.pullback (S.fromSpecResidueField s)).obj J) :=
    ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj (.mk J)).grp
  have hV := IsAbelianScheme.fibre_isAbelianVariety (G := J) s
  have hb : bc J ((𝟙 J) ^ ℓ) (S.fromSpecResidueField s) =
      ((𝟙 ((Over.pullback (S.fromSpecResidueField s)).obj J)) ^ ℓ).left := by
    rw [← pullback_map_pow]
  rw [hb]
  let V : Over (Spec (CommRingCat.of (S.residueField s))) :=
    (Over.pullback (S.fromSpecResidueField s)).obj J
  letI : GrpObj V := ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj (.mk J)).grp
  haveI : AlgebraicGeometry.IsAbelianVariety (S.residueField s) V := hV
  have e : ((𝟙 V) ^ ℓ) = (𝟙 V) ^ (ℓ : ℤ) := (zpow_natCast _ _).symm
  show Etale ((𝟙 V) ^ ℓ).left ∧ Surjective ((𝟙 V) ^ ℓ).left
  rw [e]
  exact ⟨Stacks.Groupoids.etale_zpow_id_left_of_isUnit V _ hℓ,
    Stacks.Groupoids.surjective_zpow_id_left_of_isUnit V _ hℓ⟩

/-- `[ℓ]` on an abelian scheme over a locally Noetherian base on which `ℓ` is invertible is
finite étale and surjective. -/
theorem zmul_finite_etale_surjective [IsLocallyNoetherian S] [IsAbelianScheme J]
    (hℓ : IsUnit ((ℓ : ℤ) : Γ(S, ⊤))) :
    Etale ((𝟙 J) ^ ℓ).left ∧ Surjective ((𝟙 J) ^ ℓ).left ∧ IsFinite ((𝟙 J) ^ ℓ).left := by
  have hs : ∀ s : S, IsUnit (((ℓ : ℤ) : ℤ) : S.residueField s) := fun s => by
    have := hℓ.map (S.Γevaluation s).hom
    simpa using this
  have hE := fun s => (bc_etale_surjective J ℓ s (hs s)).1
  have hS := fun s => (bc_etale_surjective J ℓ s (hs s)).2
  have h1 : Etale ((𝟙 J) ^ ℓ).left := etale_of_bc J ((𝟙 J) ^ ℓ) hE
  exact ⟨h1, surjective_of_bc J ((𝟙 J) ^ ℓ) hS, isFinite_of_etale J ((𝟙 J) ^ ℓ)⟩

end KLOS.Neron.Spec.Division
end
