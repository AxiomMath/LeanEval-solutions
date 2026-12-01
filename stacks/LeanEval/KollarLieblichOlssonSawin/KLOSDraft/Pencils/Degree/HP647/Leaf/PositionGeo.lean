module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PositionLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PositionImageDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PositionVertical
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeTop

set_option maxSynthPendingDepth 3

/-!
# Geometric input for `gen_position_nonmember`

For a closed immersion `ι : Y ⟶ X` of an integral scheme and a very ample model of `E`, evaluation
at the generic point of `Y` gives a `k`-linear map `ρ : L(E) → K(Y)` with a transcendental ratio,
such that `ι(η_Y) ∈ Supp(div P(t,s) + dE)` forces `P(ρ t, ρ s) = 0`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.ImmersionEvaluationSurjective

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem geo_core {Y : Scheme.{u}} [IsIntegral Y] (hX : NPVar X k f) (E : Div X)
    (ι : Y ⟶ X) [IsClosedImmersion ι]
    (hY : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Y) :
    letI := functionFieldAlgebra f
    letI := functionFieldAlgebra (ι ≫ f)
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E),
    ∃ (ρ : L k E →ₗ[k] Y.functionField) (v0 v1 : L k E),
      ρ v0 ≠ 0 ∧ Transcendental k (ρ v1 / ρ v0) ∧
      ∀ (s t : L k E) (d : ℕ) (P : MvPolynomial (Fin 2) k), P.IsHomogeneous d →
        binEval P (s : X.functionField) t ≠ 0 →
        ι.base (genericPoint Y) ∈ formSupp E (s : X.functionField) t d P →
        MvPolynomial.aeval ![ρ t, ρ s] P = 0 := by
  letI := functionFieldAlgebra f
  letI := functionFieldAlgebra (ι ≫ f)
  intro S Mo
  haveI := hX.irreducible
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : LocallyOfFiniteType f := by
    haveI := hX.isProper
    infer_instance
  haveI : LocallyOfFiniteType (ι ≫ f) := inferInstance
  have hc : IsConstantField X k := KLOS.Pdeg.isConstantField_of_npVar' hX
  have hg := KStr_g_eq (f := f) S
  have himm : IsImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver
      (fun i => Mo.e (Mo.b i)) Mo.generates f) := by
    have h := Mo.immersion
    rw [hg] at h
    exact h
  have himm' : IsImmersion (toProjectiveSpaceOfModule Mo.b (fun i => Mo.e (Mo.b i)) Mo.generates f) := by
    rw [AlgebraicGeometry.isImmersion_toProjectiveSpaceOfModule_iff]; exact himm
  have hφ := Stacks.ImmersionEvaluationSurjective.surjectiveOnStalks_toPolynomialModel
    (fun i => Mo.e (Mo.b i)) Mo.generates f Mo.b
  obtain ⟨i, hi, j, ind⟩ := imageDim_core_closed_top f ι (M := Mo.M) (fun i => Mo.e (Mo.b i))
    Mo.generates hφ 1 hY
  have htr := (algebraicIndependent_singleton_iff (0 : Fin 1)).1 ind
  set η : Y := genericPoint Y with hη
  set x : X := ι.base η with hx
  -- the local generator `u = b_i⁻¹`
  have hb0 : ((Mo.b i : L k E) : X.functionField) ≠ 0 := fun h => Mo.b.ne_zero i (Subtype.ext h)
  have hxsupp : x ∉ (divisorOf ((Mo.b i : L k E) : X.functionField) + E).supp := by
    rw [← Mo.support_eq _ (Mo.b.ne_zero i)]
    have h2 : x ∈ Stacks.Ample.nonvanishingLocus Mo.M (Mo.e (Mo.b i)) := hi
    rw [mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme] at h2
    simpa using h2
  set u : X.functionField := ((Mo.b i : L k E) : X.functionField)⁻¹ with hu_def
  have hu0 : u ≠ 0 := inv_ne_zero hb0
  have hu : ∀ y : CodimOne X, x ∈ closure {y.1} → X.ord u y.1 = E y := by
    intro y hy
    have h1 : (divisorOf ((Mo.b i : L k E) : X.functionField) + E) y = 0 := by
      by_contra hne
      exact hxsupp ((mem_supp_iff _ _).2 ⟨y, hne, hy⟩)
    rw [hu_def, ord_inv hb0]
    simp only [Pi.add_apply, divisorOf] at h1
    omega
  -- the local ring map `τ`
  let τ : X.presheaf.stalk x →+* Y.functionField := (ι.stalkMap η).hom
  have hτbase : ∀ a : k, τ (baseGerm f x a) = algebraMap k Y.functionField a := by
    intro a
    have h : (ι ≫ f).appTop = f.appTop ≫ ι.appTop := rfl
    have := Scheme.Hom.germ_stalkMap_apply ι ⊤ η trivial
      (f.appTop ((Scheme.ΓSpecIso (.of k)).inv a))
    exact this
  have hτm : ∀ c ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), τ c = 0 := by
    intro c hcm
    by_contra h0
    have hu1 : IsUnit (τ c) := isUnit_iff_ne_zero.2 h0
    exact (IsLocalRing.mem_maximalIdeal _).1 hcm (IsLocalHom.map_nonunit c hu1)
  obtain ⟨ρ, hρ⟩ := exists_localRho (f := f) hc E x u hu0 hu τ hτbase
  have hρ0 : ρ (Mo.b i) = 1 := by
    have := hρ (Mo.b i) 1 (by rw [map_one, hu_def, mul_inv_cancel₀ hb0])
    rw [this, map_one]
  let U := Stacks.ProjectiveFromSections.nvOpen Mo.M (Mo.e (Mo.b i))
  haveI : Nonempty U := ⟨⟨x, hi⟩⟩
  have hηU : genericPoint X ∈ U := (genericPoint_specializes x).mem_open U.isOpen hi
  let rat := Stacks.ProjectiveFromSections.ratio (fun i => Mo.e (Mo.b i)) i (j 0)
  have hmul := germ_mul_eq hc Mo.toSheafModel U hηU (Mo.b i) (Mo.b (j 0)) rat
    (Stacks.ProjectiveFromSections.ratio_smul (fun i => Mo.e (Mo.b i)) i (j 0))
  have hρ1 : ρ (Mo.b (j 0)) = Y.presheaf.germ (ι ⁻¹ᵁ U) η hi
      (ι.appLE U (ι ⁻¹ᵁ U) le_rfl rat) := by
    have hcg := hρ (Mo.b (j 0)) (X.presheaf.germ U x hi rat) (by
      rw [Scheme.algebraMap_germ_eq_germToFunctionField X hi]
      have h1 : X.germToFunctionField U rat = X.presheaf.germ U (genericPoint X) hηU rat := rfl
      rw [h1, hu_def, ← hmul, mul_assoc, mul_inv_cancel₀ hb0, mul_one])
    rw [hcg]
    exact (germ_appLE ι (W := U) (le_refl _) η (show η ∈ ι ⁻¹ᵁ U from hi) hi rat).symm
  refine ⟨ρ, Mo.b i, Mo.b (j 0), ?_, ?_, ?_⟩
  · rw [hρ0]; exact one_ne_zero
  · rw [hρ0, div_one, hρ1]
    exact htr
  · intro s t d P hP hbin hz
    exact rho_vanish hc E x u hu0 hu τ hτbase hτm ρ hρ s t d P hP hbin hz

end KLOS.HP647.Leaf

end
