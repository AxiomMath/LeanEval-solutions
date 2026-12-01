module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Dim3.ContractAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup

set_option maxSynthPendingDepth 3

/-!
# Generic flatness over an affine open (dim3, step C, scheme side)

Over an affine open `U` of an integral `k`-scheme `X` locally of finite type, two sections
`ρ₁, ρ₂ ∈ Γ(X,U)` whose germs are algebraically independent over `k` have a nonzero polynomial
`G ∈ k[x,y]` such that the stalk at every `z ∈ U` where `ρ₁ - a` and `ρ₂ - b` are nonunits has
dimension `≥ 2` as soon as `G(a,b) ≠ 0`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Bertini.Dim3

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The `k`-algebra structure on `Γ(X, U)` induced by `X ⟶ Spec k`. -/
@[instance_reducible]
def sectionsAlgebra (U : X.Opens) : Algebra k Γ(X, U) :=
  ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
    (Stacks.Bertini.baseRingHom k f)).toAlgebra

theorem sectionsAlgebra_finiteType [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := sectionsAlgebra f U; Algebra.FiniteType k Γ(X, U) := by
  letI := sectionsAlgebra f U
  have h := HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance
    ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  have h2 : RingHom.FiniteType ((f.appLE ⊤ U (by simp)).hom.comp
      (Scheme.ΓSpecIso (.of k)).inv.hom) :=
    RingHom.FiniteType.comp h (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  rw [← RingHom.finiteType_algebraMap]
  convert h2 using 1
  ext c
  rfl

theorem germ_algebraMap [IsIntegral X] {U : X.Opens} (hU : genericPoint X ∈ U) (c : k) :
    letI := sectionsAlgebra f U; letI := KLOS.functionFieldAlgebra f
    (X.presheaf.germ U (genericPoint X) hU).hom (algebraMap k Γ(X, U) c) =
      algebraMap k X.functionField c := by
  exact X.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) _ hU
    (Stacks.Bertini.baseRingHom k f c)

/-- **Generic flatness over an affine open.** -/
theorem exists_poly_stalk_dim_ge_two [IsIntegral X] [LocallyOfFiniteType f] {U : X.Opens}
    (hU : IsAffineOpen U) (hηU : genericPoint X ∈ U) (ρ₁ ρ₂ : Γ(X, U))
    (hind : letI := KLOS.functionFieldAlgebra f
      AlgebraicIndependent k ![(X.presheaf.germ U (genericPoint X) hηU).hom ρ₁,
        (X.presheaf.germ U (genericPoint X) hηU).hom ρ₂]) :
    ∃ G : MvPolynomial (Fin 2) k, G ≠ 0 ∧
      ∀ a b : k, MvPolynomial.eval (![a, b] : Fin 2 → k) G ≠ 0 →
      ∀ (z : X) (hz : z ∈ U), letI := sectionsAlgebra f U
        ¬ IsUnit ((X.presheaf.germ U z hz).hom (ρ₁ - algebraMap k Γ(X, U) a)) →
        ¬ IsUnit ((X.presheaf.germ U z hz).hom (ρ₂ - algebraMap k Γ(X, U) b)) →
        (2 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk z) := by
  letI := sectionsAlgebra f U
  letI := KLOS.functionFieldAlgebra f
  haveI : Nonempty U := ⟨⟨_, hηU⟩⟩
  haveI : Algebra.FiniteType k Γ(X, U) := sectionsAlgebra_finiteType f hU
  let φ : Γ(X, U) →ₐ[k] X.functionField :=
    { (X.presheaf.germ U (genericPoint X) hηU).hom with
      commutes' := fun c => germ_algebraMap f hηU c }
  have hind' : AlgebraicIndependent k ![ρ₁, ρ₂] := by
    refine AlgebraicIndependent.of_comp φ ?_
    convert hind using 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨G, hG0, hG⟩ := exists_poly_two_le_height ρ₁ ρ₂ hind'
  refine ⟨G, hG0, fun a b hab z hz h1 h2 => ?_⟩
  let x : U := ⟨z, hz⟩
  let P := (hU.primeIdealOf x).asIdeal
  haveI : P.IsPrime := (hU.primeIdealOf x).isPrime
  letI := X.presheaf.algebra_section_stalk x
  haveI := hU.isLocalization_stalk x
  have hmem : ∀ r : Γ(X, U), ¬ IsUnit ((X.presheaf.germ U z hz).hom r) → r ∈ P := by
    intro r hr
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk x.1) P r]
    exact (IsLocalRing.mem_maximalIdeal _).2 hr
  have := hG a b hab P inferInstance (hmem _ h1) (hmem _ h2)
  have h3 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ (P.height : WithBot ℕ∞) := WithBot.coe_le_coe.2 this
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height P (X.presheaf.stalk x.1)] at h3
  exact h3

end KLOS.Bertini.Dim3

end
