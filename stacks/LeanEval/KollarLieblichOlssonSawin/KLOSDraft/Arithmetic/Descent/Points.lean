module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points

set_option maxSynthPendingDepth 3

/-!
# Descent cluster: points of an abelian scheme `J` over `A = k[X]_f` with values in `L ⊗_k A`

* `Sec f J L = J(L ⊗_k A)`: the `L`-rational sections `𝒥(U_L)` (as `PtsAt J` along
  `A → L ⊗_k A`).
* `Sp f J L a h`: specialization `J(L ⊗_k A) → J(L)` at a point `a ∈ L` with `f(a) ≠ 0`.
* `SecMap f J ι`: functoriality `J(L ⊗ A) → J(L' ⊗ A)` in `ι : L →ₐ[k] L'`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] (f : k[X])

/-- Evaluation `k[X]_f → R` at a point `a ∈ R` with `f(a)` a unit (`R` a commutative `k`-algebra). -/
def evalAwayR {R : Type u} [CommRing R] [Algebra k R] (a : R) (h : IsUnit (Polynomial.aeval a f)) :
    Localization.Away f →ₐ[k] R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := Polynomial.aeval a) (by
    rintro ⟨_, n, rfl⟩
    simpa using h.pow n)

theorem evalAwayR_algebraMap {R : Type u} [CommRing R] [Algebra k R] (a : R)
    (h : IsUnit (Polynomial.aeval a f)) (g : k[X]) :
    evalAwayR f a h (algebraMap k[X] (Localization.Away f) g) = Polynomial.aeval a g := by
  simp [evalAwayR]

theorem evalAwayR_comp {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    (ι : L →ₐ[k] L') (a : L) (h : IsUnit (Polynomial.aeval a f))
    (h' : IsUnit (Polynomial.aeval (ι a) f)) :
    ι.comp (evalAwayR f a h) = evalAwayR f (ι a) h' := by
  apply IsLocalization.algHom_ext (Submonoid.powers f)
  apply Polynomial.algHom_ext
  change ι (evalAwayR f a h (algebraMap k[X] _ X)) = evalAwayR f (ι a) h' (algebraMap k[X] _ X)
  rw [evalAwayR_algebraMap, evalAwayR_algebraMap]
  simp

/-- The inclusion `A → L ⊗_k A`. -/
def inclA (L : Type u) [Field L] [Algebra k L] :
    Localization.Away f →+* L ⊗[k] Localization.Away f :=
  (Algebra.TensorProduct.includeRight : Localization.Away f →ₐ[k] L ⊗[k] Localization.Away f).toRingHom

/-- `J(L ⊗_k A)`, the group of `L`-rational sections. -/
abbrev Sec (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] (L : Type u)
    [Field L] [Algebra k L] : Type u :=
  PtsAt J (inclA f L)

/-- Evaluation `L ⊗_k A → L` at `a ∈ L`. -/
def evT (L : Type u) [Field L] [Algebra k L] (a : L) (h : IsUnit (Polynomial.aeval a f)) :
    L ⊗[k] Localization.Away f →ₐ[L] L :=
  Algebra.TensorProduct.lift (AlgHom.id L L) (evalAwayR f a h) (fun _ _ => Commute.all _ _)

theorem evT_comp_inclA (L : Type u) [Field L] [Algebra k L] (a : L)
    (h : IsUnit (Polynomial.aeval a f)) :
    (evT f L a h).toRingHom.comp (inclA f L) = (evalAwayR f a h).toRingHom := by
  ext x
  simp [evT, inclA]

variable (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]

/-- Specialization `J(L ⊗ A) → J(L)` at `a ∈ L`. -/
def Sp (L : Type u) [Field L] [Algebra k L] (a : L) (h : IsUnit (Polynomial.aeval a f)) :
    Sec f J L →* PtsAt J (evalAwayR f a h).toRingHom :=
  PtsAt.map J (evT f L a h).toRingHom (evT_comp_inclA f L a h)

/-- The `k`-algebra map `L ⊗ A → L' ⊗ A` induced by `ι : L → L'`. -/
def mapT {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L'] (ι : L →ₐ[k] L') :
    L ⊗[k] Localization.Away f →ₐ[k] L' ⊗[k] Localization.Away f :=
  Algebra.TensorProduct.map ι (AlgHom.id k _)

theorem mapT_comp_inclA {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    (ι : L →ₐ[k] L') : (mapT f ι).toRingHom.comp (inclA f L) = inclA f L' := by
  ext x
  simp [mapT, inclA]

/-- Functoriality of `J(L ⊗ A)` in `L`. -/
def SecMap {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L'] (ι : L →ₐ[k] L') :
    Sec f J L →* Sec f J L' :=
  PtsAt.map J (mapT f ι).toRingHom (mapT_comp_inclA f ι)

/-- Functoriality of the fibre `J_a(L)`. -/
def FibMap {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L'] (ι : L →ₐ[k] L')
    (a : L) (h : IsUnit (Polynomial.aeval a f)) (h' : IsUnit (Polynomial.aeval (ι a) f)) :
    PtsAt J (evalAwayR f a h).toRingHom →* PtsAt J (evalAwayR f (ι a) h').toRingHom :=
  PtsAt.map J ι.toRingHom (by
    rw [← evalAwayR_comp f ι a h h']; rfl)

theorem evT_mapT {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    (ι : L →ₐ[k] L') (a : L) (h : IsUnit (Polynomial.aeval a f))
    (h' : IsUnit (Polynomial.aeval (ι a) f)) :
    (evT f L' (ι a) h').toRingHom.comp (mapT f ι).toRingHom =
      ι.toRingHom.comp (evT f L a h).toRingHom := by
  have : ((evT f L' (ι a) h').restrictScalars k).comp (mapT f ι) =
      ι.comp ((evT f L a h).restrictScalars k) := by
    apply Algebra.TensorProduct.ext
    · ext x
      simp [evT, mapT]
    · apply AlgHom.ext
      intro x
      have := congrArg (fun φ => φ x) (evalAwayR_comp f ι a h h')
      simpa [evT, mapT] using this.symm
  exact congrArg AlgHom.toRingHom this

/-- Specialization commutes with extension of the field of rationality. -/
theorem Sp_SecMap {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L'] (ι : L →ₐ[k] L')
    (a : L) (h : IsUnit (Polynomial.aeval a f)) (h' : IsUnit (Polynomial.aeval (ι a) f))
    (s : Sec f J L) :
    Sp f J L' (ι a) h' (SecMap f J ι s) = FibMap f J ι a h h' (Sp f J L a h s) := by
  simp only [Sp, SecMap, FibMap, PtsAt.map_map]
  exact PtsAt.map_congr J (evT_mapT f ι a h h') _ _ s

end KLOS.Descent

end
