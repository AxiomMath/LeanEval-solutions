module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef

set_option maxSynthPendingDepth 3

/-!
# Néron specialization: definitions for the Hilbert–Kummer route (see `blueprint/B-neronSpec.md`)

* `evalAway f a h : k[X]_f →ₐ[k] k`, evaluation at a point `a` with `f(a) ≠ 0`.
* `Chart p f`: an open immersion `Spec k[X]_f ⟶ U` over `k` (the affine open `D(f) ⊆ U ⊆ ℙ¹`),
  and `Chart.pt` the rational point of `U` given by `a ∈ k`, `f(a) ≠ 0`.
* `FibreIsField φ B`: the fibre `B ⊗_A k` of an `A`-algebra `B` at `φ : A ↠ k` is a field.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

namespace KLOS.Neron.Spec

variable {k : Type u} [Field k]

/-- Evaluation `k[X]_f → k` at a point `a` with `f(a) ≠ 0`. -/
def evalAway (f : k[X]) (a : k) (h : f.eval a ≠ 0) : Localization.Away f →ₐ[k] k :=
  IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := Polynomial.aeval a) (by
    rintro ⟨_, n, rfl⟩
    simp only [map_pow, Polynomial.aeval_def, Polynomial.eval₂_id]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero n h)))

/-- A chart of `U` over `k`: an open immersion `Spec k[X]_f ⟶ U` compatible with the structure maps
(`p : U ⟶ Spec k`). In the application `p = j ≫ P1.toSpec k`, and the chart is the open `D(f)` of the
affine line `𝔸¹ ⊆ ℙ¹` inside `U`. -/
structure Chart {U : Scheme.{u}} (p : U ⟶ Spec (.of k)) (f : k[X]) where
  ι : Spec (CommRingCat.of (Localization.Away f)) ⟶ U
  [isOpenImmersion : IsOpenImmersion ι]
  comp : ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away f)))

/-- The rational point of `U` determined by `a ∈ k`, `f(a) ≠ 0`. -/
def Chart.pt {U : Scheme.{u}} {p : U ⟶ Spec (.of k)} {f : k[X]} (c : Chart p f) (a : k)
    (h : f.eval a ≠ 0) : RatPt p :=
  ⟨Spec.map (CommRingCat.ofHom (evalAway f a h).toRingHom) ≫ c.ι, by
    rw [Category.assoc, c.comp, ← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap k (Localization.Away f)) ≫
        CommRingCat.ofHom (evalAway f a h).toRingHom = 𝟙 (CommRingCat.of k) := by
      ext x
      simp
    rw [this, Spec.map_id]⟩

/-- The fibre `B ⊗_A k` of an `A`-algebra `B` over a surjection `φ : A ↠ k` is a field
(`= B / (ker φ)B` is a maximal quotient). -/
def FibreIsField {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (φ : A →+* k) : Prop :=
  (Ideal.map (algebraMap A B) (RingHom.ker φ)).IsMaximal

end KLOS.Neron.Spec

end
