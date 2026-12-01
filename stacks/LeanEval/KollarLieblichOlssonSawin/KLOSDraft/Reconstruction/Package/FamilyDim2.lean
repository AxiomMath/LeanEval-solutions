module

public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionEquality
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.StalkwiseRegular
public import StacksFrontier.AlgebraicGeometry.GenericPointGluing.AffineDecomposition

set_option maxSynthPendingDepth 3

/-!
# Components of zero schemes of sections of invertible modules
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Family

/-- (B2) Every irreducible component of the zero scheme of a nonzero section of an invertible module
on an integral finite type `K`-scheme has codimension one: `dim W ≤ dim Z + 1`. -/
theorem topologicalKrullDim_le_component_add_one {K : Type u} [Field K] {W : Scheme.{u}}
    [IsIntegral W] (r : W ⟶ Spec (.of K)) [LocallyOfFiniteType r] (L : W.Modules)
    [SheafOfModules.IsInvertible W.sheaf.obj W.ringCatSheaf.property L] (s : Γ(L, ⊤)) (hs : s ≠ 0)
    (Z : Set (zeroScheme W L s).subscheme)
    (hZ : Z ∈ irreducibleComponents (zeroScheme W L s).subscheme) :
    topologicalKrullDim W ≤ topologicalKrullDim Z + 1 := by
  set C := Stacks.Chow.fieldChowSituation K
  set D := Stacks.Divisors.zeroScheme W L s
  have hD : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    AlgebraicGeometry.isEffectiveCartierDivisor_zeroScheme_of_ne_zero L s hs
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian r
  -- `dim W` is a natural number.
  have hWdim : topologicalKrullDim W =
      ((Stacks.Chow.relativeDimension C.dimensionFunction r (genericPoint W)).toNat : ℕ) := by
    simpa using Stacks.Chow.topologicalKrullDim_eq_relativeDimension_toNat C (fun _ _ => rfl) r (𝟙 W)
      (genericPoint W) (genericPoint_spec W)
  set n := (Stacks.Chow.relativeDimension C.dimensionFunction r (genericPoint W)).toNat
  have hZne : Z.Nonempty := hZ.1.nonempty
  by_cases h0 : n = 0
  · rw [hWdim, h0]
    have : (0 : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
      obtain ⟨z, hz⟩ := hZne
      haveI : Nonempty (TopologicalSpace.IrreducibleCloseds Z) :=
        ⟨⟨closure {⟨z, hz⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      exact Order.krullDim_nonneg
    calc ((0 : ℕ) : WithBot ℕ∞) = 0 := rfl
      _ ≤ topologicalKrullDim Z := this
      _ ≤ topologicalKrullDim Z + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hdimW : topologicalKrullDim W = ((d + 1 : ℕ) : WithBot ℕ∞) := by rw [hWdim, hd]
  have hn : Stacks.Chow.schemeDeltaDimension C r = (((d + 1 : ℕ) : ℤ) : EInt) :=
    Stacks.Chow.schemeDeltaDimension_fieldChowSituation_eq_of_topologicalKrullDim_eq r hdimW
  set ξ := hZ.1.genericPoint
  have hξ : IsGenericPoint ξ Z := hZ.1.isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents Z hZ)
  have hco : Order.coheight (D.subschemeι.base ξ) = 1 := by
    exact_mod_cast (ringKrullDim_stalk_eq_coheight (D.subschemeι.base ξ)).symm.trans
      (AlgebraicGeometry.ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor D hD ξ
        ⟨⟨Z, hZ⟩, hξ⟩)
  have hrel : Stacks.Chow.relativeDimension C.dimensionFunction r (D.subschemeι.base ξ) =
      ((d + 1 : ℕ) : ℤ) - 1 :=
    Stacks.Chow.relativeDimension_eq_sub_one_of_coheight_eq_one C r hn hco
  have hclosed : IsClosed (D.subschemeι.base '' Z) :=
    D.subschemeι.isClosedEmbedding.isClosedMap _ (isClosed_of_mem_irreducibleComponents Z hZ)
  have hmem : D.subschemeι.base ξ ∈ D.subschemeι.base '' Z := ⟨ξ, hξ.mem, rfl⟩
  have hlow := Stacks.Chow.toNat_relativeDimension_le_topologicalKrullDim_of_mem C
    (fun _ _ => rfl) r hclosed hmem
  rw [hrel, show (((((d + 1 : ℕ) : ℤ) - 1).toNat : ℕ) : WithBot ℕ∞) = (d : WithBot ℕ∞) by
    norm_num] at hlow
  have hZdim : topologicalKrullDim Z = topologicalKrullDim (D.subschemeι.base '' Z) := by
    have hemb : Topology.IsEmbedding (fun z : Z => D.subschemeι.base z) :=
      D.subschemeι.isClosedEmbedding.isEmbedding.comp Topology.IsEmbedding.subtypeVal
    have hr : Set.range (fun z : Z => D.subschemeι.base z) = D.subschemeι.base '' Z :=
      (Set.image_eq_range _ _).symm
    rw [IsHomeomorph.topologicalKrullDim_eq _ hemb.toHomeomorph.isHomeomorph, hr]
  rw [hdimW, hZdim]
  calc ((d + 1 : ℕ) : WithBot ℕ∞) = (d : WithBot ℕ∞) + 1 := by norm_num
    _ ≤ topologicalKrullDim (D.subschemeι.base '' Z) + 1 := by gcongr

/-- (B3) On a reduced locally Noetherian scheme, the zero scheme of a section of an invertible module
that does not vanish at any generic point of an irreducible component is an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_zeroScheme_of_isReduced {D : Scheme.{u}} [IsReduced D]
    [IsLocallyNoetherian D] (N : D.Modules)
    [SheafOfModules.IsInvertible D.sheaf.obj D.ringCatSheaf.property N] (σ : Γ(N, ⊤))
    (h : ∀ Z ∈ irreducibleComponents D, ∀ ξ : D, IsGenericPoint ξ Z →
      ξ ∉ (zeroScheme D N σ).support) :
    Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme D N σ) := by
  classical
  set I := zeroScheme D N σ
  refine Stacks.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen I fun x => ?_
  obtain ⟨U, hxU, -, ⟨e⟩⟩ := AlgebraicGeometry.exists_affineOpens_linearEquiv_le D N x ⊤ trivial
  set a : Γ(D, U.1) := e (N.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op σ) with ha
  have hideal : I.ideal U = Ideal.span {a} :=
    Stacks.Divisors.zeroScheme_ideal_of_trivialization D N σ U e a rfl
  refine ⟨U.1, U.2, hxU, a, ?_, hideal⟩
  have : IsReduced Γ(D, U.1) := inferInstance
  have hmem : a ∈ nonZeroDivisors Γ(D, U.1) := by
    rw [Stacks.AlgebraicGeometry.GenericPointGluing.mem_nonZeroDivisors_iff_forall_notMem_minimalPrimes]
    intro q hq haq
    obtain ⟨η, rfl⟩ := Stacks.AlgebraicGeometry.GenericPointGluing.exists_primeIdealOf_eq U.2 q hq
    have htop := (Stacks.Divisors.stalk_eq_top_iff_notMem_support I η.1.1).mpr
      (h _ η.1.2 _ isGenericPoint_closure)
    rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ I _ U η.2, hideal, Ideal.map_span,
      Set.image_singleton, Ideal.span_singleton_eq_top] at htop
    letI := D.presheaf.algebra_section_stalk (⟨η.1.1, η.2⟩ : U.1)
    haveI := U.2.isLocalization_stalk ⟨η.1.1, η.2⟩
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (D.presheaf.stalk η.1.1)
      (U.2.primeIdealOf ⟨η.1.1, η.2⟩).asIdeal a).mp htop haq
  exact isRegular_iff_mem_nonZeroDivisors.mpr hmem

end KLOS.Family

end
