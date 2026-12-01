module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Ample
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODTensor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantFieldKStr
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Morphism
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData
public import StacksFrontier.AlgebraicGeometry.RegularSectionSequence.Basic

set_option maxSynthPendingDepth 3

/-!
# Bridge between function-field linear systems and invertible sheaves

For `X` normal projective integral over a field with constant field `κ` and `E` an ample divisor
(in the sense `KLOS.IsBasisAmple`), the module `L κ E ⊂ K(X)` is the space of global sections of an
invertible `𝒪_X`-module `𝒪(E)`, and the support of `div f + E` is the zero locus of the
corresponding section.  We package this as `KLOS.SheafModel`: a (non-canonical, but unique up to
isomorphism) invertible module `𝒪(E)` together with the identification of sections.

* `KLOS.KStr` : a structure morphism `g : X ⟶ Spec κ` (projective, geometrically integral)
  compatible with `κ → K(X)`; exists as `κ = Γ(X, 𝒪_X)` (`KLOS.exists_kStr`).
* `KLOS.SheafModel` : `𝒪(E)` with `L κ E ≃ Γ(𝒪(E), ⊤)` and `Supp Z(s_f) = Supp(div f + E)`.
* `KLOS.VeryAmpleModel` : in addition a `κ`-basis of `L κ E` giving an immersion into `ℙ^N_κ`
  (the hypotheses of Bertini, `KLOS.bertini_geometricallyReduced`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
instance (X : Scheme.{u}) [IsIntegral X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨genericPoint X, trivial⟩⟩

variable (κ : Type u) [Field κ] [Algebra κ X.functionField]

/-- A `κ`-structure on `X` compatible with `κ → K(X)`: `X` is a projective geometrically integral
`κ`-scheme whose function field contains `κ` in the given way. -/
structure KStr (X : Scheme.{u}) [IsIntegral X] (κ : Type u) [Field κ]
    [Algebra κ X.functionField] where
  g : X ⟶ Spec (.of κ)
  isProjective : IsProjectiveHom g
  geometricallyReduced : GeometricallyReduced g
  geometricallyIrreducible : GeometricallyIrreducible g
  compat : ∀ c : κ, X.germToFunctionField ⊤ (((Scheme.ΓSpecIso (.of κ)).inv ≫ g.appTop) c) =
    algebraMap κ X.functionField c

/-- The ring map `κ → Γ(X, ⊤)` of a `κ`-structure. -/
def KStr.alg (S : KStr X κ) : κ →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of κ)).inv ≫ S.g.appTop).hom

variable {κ} in
/-- `𝒪(E)` as an invertible module, with `L κ E ≃ Γ(𝒪(E), ⊤)` identifying the sections and
`Supp Z(s_f) = Supp (div f + E)` (the zero locus of the section corresponding to `f`). -/
structure SheafModel (S : KStr X κ) (E : Div X) where
  M : X.Modules
  inv : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M
  inv' : Stacks.Ample.IsInvertibleModule X M
  e : L κ E ≃+ Γ(M, ⊤)
  e_smul : ∀ (c : κ) (f : L κ E), e (c • f) = S.alg κ c • e f
  support_eq : ∀ f : L κ E, f ≠ 0 →
    (zeroScheme X M (e f)).support = (divisorOf (f : X.functionField) + E).supp
  isAmple : Scheme.Modules.IsAmple X M
  /-- `M` is (canonically) the sheaf `𝒪(E) ⊂ K(X)` of `KLOS.OD E` (available on a normal `X`). -/
  isoOD : ∀ [IsNormal X], M ≅ OD E
  /-- The identification `e` of sections is the tautological one under `isoOD`. -/
  isoOD_e : ∀ [IsNormal X] (hc : IsConstantField X κ) (f : L κ E),
    ((isoOD).hom.val.app (Opposite.op ⊤)).hom (e f) = odSectionsEquiv κ E hc f

attribute [instance] SheafModel.inv SheafModel.inv'

variable {κ} {S : KStr X κ} {E : Div X}

/-- The zero scheme `Z(f) ⊂ X` of a section `f ∈ L κ E`. -/
def SheafModel.zero (Mo : SheafModel S E) (f : L κ E) : Scheme.{u} :=
  (zeroScheme X Mo.M (Mo.e f)).subscheme

/-- The structure morphism `Z(f) ⟶ Spec κ`. -/
def SheafModel.zeroToSpec (Mo : SheafModel S E) (f : L κ E) : Mo.zero f ⟶ Spec (.of κ) :=
  (zeroScheme X Mo.M (Mo.e f)).subschemeι ≫ S.g

/-- A *geometrically reduced member* of `|E|`: a nonzero section whose zero scheme is
geometrically reduced over `κ`. -/
def SheafModel.IsReducedMember (Mo : SheafModel S E) (f : L κ E) : Prop :=
  f ≠ 0 ∧ GeometricallyReduced (Mo.zeroToSpec f)

/-- The base scheme `B = Z(f) ∩ Z(g)`. -/
def SheafModel.base (Mo : SheafModel S E) (f g : L κ E) : Scheme.{u} :=
  Limits.pullback (zeroScheme X Mo.M (Mo.e f)).subschemeι (zeroScheme X Mo.M (Mo.e g)).subschemeι

/-- The structure morphism `B ⟶ Spec κ`. -/
def SheafModel.baseToSpec (Mo : SheafModel S E) (f g : L κ E) : Mo.base f g ⟶ Spec (.of κ) :=
  Limits.pullback.fst _ _ ≫ (zeroScheme X Mo.M (Mo.e f)).subschemeι ≫ S.g

/-- KLOS 3.3.13: `(f, g)` is a *good pair* if `f, g` are linearly independent and
`B = Z(f) ∩ Z(g)` is geometrically reduced with all irreducible components of dimension
`dim X - 2` (`B` may be empty). -/
def SheafModel.IsGoodPair (Mo : SheafModel S E) (f g : L κ E) : Prop :=
  LinearIndependent κ ![f, g] ∧ GeometricallyReduced (Mo.baseToSpec f g) ∧
    ∀ Z ∈ irreducibleComponents (Mo.base f g), topologicalKrullDim Z + 2 = topologicalKrullDim X

/-- The hypotheses of Bertini: a `κ`-basis of `L κ E` whose sections generate `𝒪(E)` and define
an immersion into `ℙ^N_κ`. -/
structure VeryAmpleModel (S : KStr X κ) (E : Div X) extends SheafModel S E where
  N : ℕ
  b : Module.Basis (Fin (N + 1)) κ (L κ E)
  generates : Stacks.ProjectiveFromSections.GeneratesStalks (fun i => e (b i))
  immersion : IsImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver
    (fun i => e (b i)) generates S.g)

/-- Existence of the `κ`-structure (`κ = Γ(X, 𝒪_X)` for `X` normal projective with constant field
`κ`; partly the job of W-kappa, `exists_constantField`). Uses the standing hypotheses of
`KLOS.GoodVariety` (inlined to keep this file below `Reconstruction/Package`). -/
theorem exists_kStr (hnorm : IsNormalScheme X) {K : Type u} [Field K] (f : X ⟶ Spec (.of K))
    (hf : IsProjectiveHom f) [CharZero K] (hc : IsConstantField X κ) : Nonempty (KStr X κ) := by
  obtain ⟨g, h1, h2, h3, h4⟩ := exists_structureMorphism X hnorm f hf κ hc
  exact ⟨⟨g, h1, h2, h3, h4⟩⟩

-- `KLOS.exists_veryAmpleModel` (EF-3) is in `KLOSDraft.LinearSystems.VeryAmple`.


end KLOS

end
