module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Linearity.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.OrdFacts

set_option maxSynthPendingDepth 3

/-!
# Residue fields of geometrically integral prime divisors

If `y` is a geometrically integral prime divisor (char 0) and `a ∈ 𝒪_{X,y}` has residue
algebraic over `k`, then `a ≡ c` modulo the maximal ideal for some `c ∈ k`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- The structure map `k → 𝒪_{X,x}`. -/
def stalkConst (f : X ⟶ Spec (.of k)) (x : X) : k →+* X.presheaf.stalk x :=
  (X.presheaf.germ ⊤ x trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)

theorem algebraMap_stalkConst [IrreducibleSpace X] (x : X) (c : k) :
    algebraMap (X.presheaf.stalk x) X.functionField (stalkConst f x c) =
      @algebraMap k X.functionField _ _ (functionFieldAlgebra f) c := by
  have hx : x ∈ (⊤ : X.Opens) := trivial
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨x, hx⟩⟩
  unfold stalkConst
  simp only [RingHom.comp_apply]
  rw [Scheme.algebraMap_germ_eq_germToFunctionField X hx]
  rfl

theorem exists_const_sub_mem_maximal [CharZero k] (y : CodimOne X) (hy : IsGeomIntegralDiv f y)
    (a : X.presheaf.stalk y.1) (g : k[X]) (hg : g ≠ 0)
    (h : eval₂ (stalkConst f y.1) a g ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y.1)) :
    ∃ c : k, a - stalkConst f y.1 c ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y.1) := by
  have key := residueField_algebraic_of_isGeomIntegralDiv f y hy
  letI : Algebra k (X.residueField y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation y.1).hom.toAlgebra
  let ρ : X.presheaf.stalk y.1 →+* X.residueField y.1 := IsLocalRing.residue _
  have hmap : algebraMap k (X.residueField y.1) = ρ.comp (stalkConst f y.1) := rfl
  have h0 : aeval (ρ a) g = 0 := by
    have hz : ρ (eval₂ (stalkConst f y.1) a g) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 h
    rw [aeval_def, hmap, ← Polynomial.hom_eval₂]
    exact hz
  have halg : IsAlgebraic k (ρ a) := ⟨g, hg, h0⟩
  obtain ⟨c, hc⟩ := key _ halg
  refine ⟨c, ?_⟩
  rw [← IsLocalRing.residue_eq_zero_iff]
  change ρ (a - stalkConst f y.1 c) = 0
  rw [map_sub]
  have : algebraMap k (X.residueField y.1) c = ρ (stalkConst f y.1 c) := rfl
  rw [← this, ← hc, sub_self]

end KLOS.HP647.Leaf

end
