module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

set_option maxSynthPendingDepth 3

/-!
# D2: the kernel of a homomorphism into an abelian scheme is finite over a dense open

Let `U` be a scheme, `𝒜 → U` a proper group scheme (e.g. `B ×_k U` for an abelian variety `B/k`),
`𝒥 → U` a separated group scheme (e.g. an abelian scheme) and `τ : 𝒜 ⟶ 𝒥` a homomorphism over `U`.
The kernel `ker τ = 𝒜 ×_𝒥 U` (pullback of `τ` along the unit section) is a closed subscheme of `𝒜`,
hence proper over `U`.  If its generic fibre is finite then it is finite over a nonempty open
`W ⊆ U` (Stacks 02UP: proper + finite fibre at a point ⇒ finite over a neighbourhood).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry MonObj

universe u

namespace KLOS.Descent

variable {U : Scheme.{u}}

/-- The kernel of `τ : 𝒜 ⟶ 𝒥` (a morphism in `Over U` of group objects): the pullback of `τ` along
the unit section of `𝒥`. -/
abbrev kerScheme {𝒜 𝒥 : Over U} [GrpObj 𝒥] (τ : 𝒜 ⟶ 𝒥) : Scheme.{u} :=
  pullback τ.left η[𝒥].left

/-- The structure morphism `ker τ ⟶ U`. -/
abbrev kerHom {𝒜 𝒥 : Over U} [GrpObj 𝒥] (τ : 𝒜 ⟶ 𝒥) : kerScheme τ ⟶ U :=
  pullback.fst τ.left η[𝒥].left ≫ 𝒜.hom

instance isClosedImmersion_unit (𝒥 : Over U) [GrpObj 𝒥] [IsSeparated 𝒥.hom] :
    IsClosedImmersion η[𝒥].left := by
  have h : η[𝒥].left ≫ 𝒥.hom = 𝟙 U := by simpa using Over.w η[𝒥]
  have : IsClosedImmersion (η[𝒥].left ≫ 𝒥.hom) := by rw [h]; haveI : IsIso (𝟙 U) := inferInstance; infer_instance
  exact IsClosedImmersion.of_comp η[𝒥].left 𝒥.hom

instance isProper_kerHom {𝒜 𝒥 : Over U} [GrpObj 𝒥] [IsSeparated 𝒥.hom] [IsProper 𝒜.hom]
    (τ : 𝒜 ⟶ 𝒥) : IsProper (kerHom τ) := by
  have : IsClosedImmersion (pullback.fst τ.left η[𝒥].left) := inferInstance
  infer_instance

/-- **D2.** If the kernel of a homomorphism `τ : 𝒜 ⟶ 𝒥` of group schemes over an integral scheme `U`
(`𝒜 → U` proper, `𝒥 → U` separated) has finite generic fibre, then it is finite over a nonempty
open `W ⊆ U`. -/
theorem finite_kernel_open [IsIntegral U] {𝒜 𝒥 : Over U} [GrpObj 𝒜] [GrpObj 𝒥] [IsSeparated 𝒥.hom]
    [IsProper 𝒜.hom] (τ : 𝒜 ⟶ 𝒥) [IsMonHom τ]
    (hgen : (kerHom τ ⁻¹' {genericPoint U}).Finite) :
    ∃ W : U.Opens, Nonempty W ∧ IsFinite (kerHom τ ∣_ W) := by
  obtain ⟨V, hV, hfin⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton
    (kerHom τ) (genericPoint U) hgen
  exact ⟨V, ⟨⟨_, hV⟩⟩, hfin⟩

end KLOS.Descent

end
