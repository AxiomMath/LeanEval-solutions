module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs

set_option maxSynthPendingDepth 3

/-!
# Descent cluster (generalised base): points of an abelian scheme `J` over `Ab` with values in
`L ⊗_k Ab` (port of `Points.lean`, `A = k[X]_f` replaced by an arbitrary `k`-algebra `Ab`)

* `Sec (k := k) Ab J L = J(L ⊗_k Ab)`: the `L`-rational sections `𝒥(U_L)` (as `PtsAt J` along
  `Ab → L ⊗_k Ab`).
* `Sp φ J`: specialization `J(L ⊗ Ab) → J(L)` at a `k`-algebra map `φ : Ab → L`.
* `SecMap J ι`: functoriality `J(L ⊗ Ab) → J(L' ⊗ Ab)` in `ι : L →ₐ[k] L'`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent.G

variable {k : Type u} [Field k] (Ab : Type u) [CommRing Ab] [Algebra k Ab]

/-- The inclusion `Ab → L ⊗_k Ab`. -/
def inclA (L : Type u) [Field L] [Algebra k L] : Ab →+* L ⊗[k] Ab :=
  (Algebra.TensorProduct.includeRight : Ab →ₐ[k] L ⊗[k] Ab).toRingHom

/-- `J(L ⊗_k Ab)`, the group of `L`-rational sections. -/
abbrev Sec (J : Over (Spec (CommRingCat.of Ab))) [GrpObj J] (L : Type u)
    [Field L] [Algebra k L] : Type u :=
  PtsAt J (inclA (k := k) Ab L)

/-- Evaluation `L ⊗_k Ab → L` at a `k`-point `φ : Ab → L`. -/
def evT (L : Type u) [Field L] [Algebra k L] (φ : Ab →ₐ[k] L) : L ⊗[k] Ab →ₐ[L] L :=
  Algebra.TensorProduct.lift (AlgHom.id L L) φ (fun _ _ => Commute.all _ _)

theorem evT_comp_inclA (L : Type u) [Field L] [Algebra k L] (φ : Ab →ₐ[k] L) :
    (evT Ab L φ).toRingHom.comp (inclA Ab L) = φ.toRingHom := by
  ext x
  simp [evT, inclA]

variable (J : Over (Spec (CommRingCat.of Ab))) [GrpObj J]

/-- Specialization `J(L ⊗ Ab) → J(L)` at `φ : Ab → L`. -/
def Sp (L : Type u) [Field L] [Algebra k L] (φ : Ab →ₐ[k] L) :
    Sec (k := k) Ab J L →* PtsAt J φ.toRingHom :=
  PtsAt.map J (evT Ab L φ).toRingHom (evT_comp_inclA Ab L φ)

/-- The `k`-algebra map `L ⊗ Ab → L' ⊗ Ab` induced by `ι : L → L'`. -/
def mapT {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L'] (ι : L →ₐ[k] L') :
    L ⊗[k] Ab →ₐ[k] L' ⊗[k] Ab :=
  Algebra.TensorProduct.map ι (AlgHom.id k _)

theorem mapT_comp_inclA {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    (ι : L →ₐ[k] L') : (mapT Ab ι).toRingHom.comp (inclA Ab L) = inclA Ab L' := by
  ext x
  simp [mapT, inclA]

/-- Functoriality of `J(L ⊗ Ab)` in `L`. -/
def SecMap {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L'] (ι : L →ₐ[k] L') :
    Sec (k := k) Ab J L →* Sec (k := k) Ab J L' :=
  PtsAt.map J (mapT Ab ι).toRingHom (mapT_comp_inclA Ab ι)

/-- Functoriality of the fibre `J_φ(L)`. -/
def FibMap {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L'] (ι : L →ₐ[k] L')
    (φ : Ab →ₐ[k] L) :
    PtsAt J φ.toRingHom →* PtsAt J (ι.comp φ).toRingHom :=
  PtsAt.map J ι.toRingHom (by ext x; rfl)

theorem evT_mapT {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    (ι : L →ₐ[k] L') (φ : Ab →ₐ[k] L) :
    (evT Ab L' (ι.comp φ)).toRingHom.comp (mapT Ab ι).toRingHom =
      ι.toRingHom.comp (evT Ab L φ).toRingHom := by
  have : ((evT Ab L' (ι.comp φ)).restrictScalars k).comp (mapT Ab ι) =
      ι.comp ((evT Ab L φ).restrictScalars k) := by
    apply Algebra.TensorProduct.ext
    · ext x
      simp [evT, mapT]
    · apply AlgHom.ext
      intro x
      simp [evT, mapT]
  exact congrArg AlgHom.toRingHom this

/-- Specialization commutes with extension of the field of rationality. -/
theorem Sp_SecMap {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    (ι : L →ₐ[k] L') (φ : Ab →ₐ[k] L) (s : Sec (k := k) Ab J L) :
    Sp Ab J L' (ι.comp φ) (SecMap Ab J ι s) = FibMap Ab J ι φ (Sp Ab J L φ s) := by
  simp only [Sp, SecMap, FibMap]
  rw [PtsAt.map_map, PtsAt.map_map]
  exact PtsAt.map_congr J (evT_mapT Ab ι φ) _ _ s

end KLOS.Descent.G

end
