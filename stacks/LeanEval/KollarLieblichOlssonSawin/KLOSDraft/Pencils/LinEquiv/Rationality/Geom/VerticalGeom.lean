module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.Pole.Hartogs

set_option maxSynthPendingDepth 3

/-!
# Geometric inputs for `exists_vertical_of_place` (normal projective `X`)

* `isValuationRing_stalk` (EXTERNAL, standard): for a codimension-one point `y` of a normal
  Noetherian integral scheme `𝒪_{X,y}` is a DVR, hence a valuation ring of `K(X)`.
* `exists_pole_codimOne` (EXTERNAL, Hartogs + `Γ(X,𝒪) = ` finite over `k`): a transcendental
  `g ∈ K(X)` is not regular at some codimension-one point.
* `algebraMap_mem_stalk`: the constants `k ⊂ K(X)` are regular everywhere.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Rat

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem valuationRing_mem_or_inv_mem {R K : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (g : K) :
    g ∈ Set.range (algebraMap R K) ∨ g⁻¹ ∈ Set.range (algebraMap R K) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) g
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond a (b : R)
  · -- a * c = b
    by_cases ha : a = 0
    · left; exact ⟨0, by simp [ha]⟩
    · right
      refine ⟨c, ?_⟩
      have hb' : algebraMap R K b ≠ 0 := by
        simpa using (nonZeroDivisors.ne_zero hb)
      have ha' : algebraMap R K a ≠ 0 := by simpa using ha
      rw [inv_div]
      field_simp
      rw [← hc]; simp [map_mul]; ring
  · left
    refine ⟨c, ?_⟩
    have hb' : algebraMap R K b ≠ 0 := by simpa using (nonZeroDivisors.ne_zero hb)
    rw [eq_div_iff hb', ← hc]; simp [map_mul]; ring

/-- `𝒪_{X,y}` is a valuation ring of `K(X)` for a codimension-one point of a normal Noetherian
integral scheme (a one-dimensional Noetherian normal local domain is a DVR). -/
theorem isValuationRing_stalk [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f)
    (y : CodimOne X) (g : X.functionField) (hg : g ≠ 0) :
    g ∈ Set.range (algebraMap (X.presheaf.stalk y.1) X.functionField) ∨
      g⁻¹ ∈ Set.range (algebraMap (X.presheaf.stalk y.1) X.functionField) := by
  haveI := hX.irreducible
  haveI : IsDomain (X.presheaf.stalk y.1) := (hX.normal y.1).1
  haveI : IsIntegrallyClosed (X.presheaf.stalk y.1) := (hX.normal y.1).2
  haveI : Ring.KrullDimLE 1 (X.presheaf.stalk y.1) := krullDimLE_of_coheight_le y.2.le
  haveI : IsNoetherianRing (X.presheaf.stalk y.1) := inferInstance
  haveI : IsLocalRing (X.presheaf.stalk y.1) := inferInstance
  have hnf : ¬ IsField (X.presheaf.stalk y.1) := by
    intro hF
    have h0 := ringKrullDim_stalk_eq_coheight y.1
    rw [y.2, ringKrullDim_eq_zero_of_isField hF] at h0
    simp at h0
  have T := IsDiscreteValuationRing.TFAE (X.presheaf.stalk y.1) hnf
  have h3 : IsIntegrallyClosed (X.presheaf.stalk y.1) ∧
      ∃! P : Ideal (X.presheaf.stalk y.1), P ≠ ⊥ ∧ P.IsPrime := by
    refine ⟨inferInstance, IsLocalRing.maximalIdeal _, ⟨?_, inferInstance⟩, fun P hP => ?_⟩
    · exact IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnf
    · have hmax := (Ring.krullDimLE_one_iff_of_isPrime_bot (R := X.presheaf.stalk y.1)).mp
        inferInstance P hP.1 hP.2
      exact IsLocalRing.eq_maximalIdeal hmax
  have hD : IsDiscreteValuationRing (X.presheaf.stalk y.1) := (T.out 4 1 (by simp) (by simp)).mp h3
  haveI : ValuationRing (X.presheaf.stalk y.1) := (T.out 1 2 (by simp) (by simp)).mp hD
  exact valuationRing_mem_or_inv_mem g

/-- **Hartogs.** On a normal Noetherian integral scheme a function regular at all codimension-one
points is a global section; for `X` proper over `k`, `Γ(X, 𝒪_X)` is algebraic over `k`. Hence a
transcendental `g ∈ K(X)` has a pole along some prime divisor. -/
theorem exists_pole_codimOne [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ g : X.functionField, Transcendental k g →
      ∃ y : CodimOne X, g ∉ Set.range (algebraMap (X.presheaf.stalk y.1) X.functionField) :=
  Pole.exists_pole_codimOne_aux hX

/-- The constants `k ⊂ K(X)` are regular at every point. -/
theorem algebraMap_mem_stalk [IsIntegral X] (hX : NPVar X k f) (y : X) (a : k) :
    letI := functionFieldAlgebra f
    algebraMap k X.functionField a ∈
      Set.range (algebraMap (X.presheaf.stalk y) X.functionField) := by
  letI := functionFieldAlgebra f
  refine ⟨(X.presheaf.germ ⊤ y trivial).hom
    (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)), ?_⟩
  haveI := hX.irreducible
  rw [Scheme.algebraMap_germ_eq_germToFunctionField X (U := ⊤) (x := y) trivial]
  rfl

end KLOS.Rat

end
