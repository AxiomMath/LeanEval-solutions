module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Defs

set_option maxSynthPendingDepth 3

/-!
# Definitions: completely split points and the degree as maximal fibre cardinality (book 6.2.1, 6.2.2, 6.2.4)

All three are proved nodes (cluster P-deg).  `fieldDeg π` is `[K(Y) : K(X)]` for a dominant
morphism of integral schemes; `IsCompletelySplitAt π t` says the fibre over `t` is a reduced
disjoint union of copies of `Spec κ(t)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

/-- The field extension `K(X) ⊂ K(Y)` induced by a dominant morphism of integral schemes. -/
def fieldHom {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (π : Y ⟶ X)
    (h : π (genericPoint Y) = genericPoint X) : X.functionField →+* Y.functionField :=
  (π.stalkMap (genericPoint Y)).hom.comp (X.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom.hom

/-- `[K(Y) : K(X)]`. -/
def fieldDeg {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (π : Y ⟶ X)
    (h : π (genericPoint Y) = genericPoint X) : ℕ :=
  letI := (fieldHom π h).toAlgebra
  Module.finrank X.functionField Y.functionField

/-- The fibre of `π` over `t` is a reduced disjoint union of copies of `Spec κ(t)`: every point
`c` over `t` has `κ(c) = κ(t)` and `𝔪_t 𝒪_{Y,c} = 𝔪_c`. -/
def IsCompletelySplitAt {X Y : Scheme.{u}} (π : Y ⟶ X) (t : X) : Prop :=
  ∀ c : Y, π c = t → Function.Bijective (π.residueFieldMap c) ∧
    Ideal.map (π.stalkMap c).hom (IsLocalRing.maximalIdeal (X.presheaf.stalk (π c))) =
      IsLocalRing.maximalIdeal (Y.presheaf.stalk c)

/-- `B ⧸ m B ≅ (A ⧸ m)^n` as `A`-algebras: the fibre of `Spec B → Spec A` over `V(m)` is `n`
disjoint reduced copies of `Spec (A/m)`. -/
def IsSplitAlg {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (m : Ideal A) (n : ℕ) :
    Prop :=
  letI := φ.toAlgebra
  Nonempty ((B ⧸ m.map φ) ≃ₐ[A] (Fin n → A ⧸ m))

end KLOS

end
