module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Bridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeBasics.Curves
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Components
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeRegularSection
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits
public import StacksFrontier.AlgebraicGeometry.Divisors.LocallyPrincipalLowDimensionalPoint
public import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzCompletedStalkDepthCriterion
public import StacksFrontier.AlgebraicGeometry.Divisors.ClosedSubschemeDimensionDrop
public import StacksFrontier.AlgebraicGeometry.Chow.DenominatorQuotients.ComponentIndexDimension

set_option maxSynthPendingDepth 3

/-!
# Restricting a section to an integral closed subscheme (Cartier divisor on `closure {z}`)

* `exists_effectiveCartier_of_section`: for `z` outside the zero locus of a section `t` of an
  invertible `M`, `t|_{closure z}` cuts out an effective Cartier divisor `Dv` with
  `M|_Z ≅ 𝒪_Z(Dv)` and underlying set `Z ∩ Z(t)` (Stacks 0B6Y, 02OR).
* `topologicalKrullDim_effectiveCartier_eq`: a nonempty such divisor on `Z` of dimension `s+1`
  has dimension exactly `s` (Krull + the dimension formula).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Step

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

section

variable [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

omit [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] in
theorem iso_comap_zeroScheme (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (t : Γ(M, ⊤))
    (W : X.IdealSheafData) (hW : IsIntegral W.subscheme)
    (hle : ¬ Stacks.Divisors.zeroScheme X M t ≤ W) :
    Stacks.Divisors.IsEffectiveCartierDivisor ((Stacks.Divisors.zeroScheme X M t).comap W.subschemeι) ∧
    Nonempty ((Scheme.Modules.pullback W.subschemeι).obj M ≅
        (Stacks.Divisors.invertibleSheaf ((Stacks.Divisors.zeroScheme X M t).comap W.subschemeι) :
          W.subscheme.Modules)) := by
  have hcart := Stacks.Divisors.isEffectiveCartierDivisor_comap_zeroScheme_of_isIntegral M t W hW hle
  refine ⟨hcart, ?_⟩
  have hpb := Stacks.Divisors.zeroScheme_pullback W.subschemeι M t
  have hs0 : AlgebraicGeometry.pullbackGlobalSections W.subschemeι M t ≠ 0 := by
    refine Stacks.Divisors.ne_zero_of_isEffectiveCartierDivisor_zeroScheme
      (X := W.subscheme) ((Scheme.Modules.pullback W.subschemeι).obj M) (AlgebraicGeometry.pullbackGlobalSections W.subschemeι M t) ?_
    rw [hpb]; exact hcart
  have hreg : ∀ U : W.subscheme.Opens, Function.Injective fun r : Γ(W.subscheme, U) =>
      r • ((Scheme.Modules.pullback W.subschemeι).obj M).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (AlgebraicGeometry.pullbackGlobalSections W.subschemeι M t) :=
    fun U r r' h => AlgebraicGeometry.eq_of_smul_map_le_top_eq_of_isIntegral _ (AlgebraicGeometry.pullbackGlobalSections W.subschemeι M t) hs0 U h
  have e := AlgebraicGeometry.invertibleSheafIsoZeroScheme
    ((Scheme.Modules.pullback W.subschemeι).obj M) (AlgebraicGeometry.pullbackGlobalSections W.subschemeι M t) hreg
  have hpb' : AlgebraicGeometry.zeroScheme W.subscheme ((Scheme.Modules.pullback W.subschemeι).obj M)
      (AlgebraicGeometry.pullbackGlobalSections W.subschemeι M t) =
      (Stacks.Divisors.zeroScheme X M t).comap W.subschemeι := hpb
  rw [hpb'] at e
  exact ⟨e⟩

theorem range_comap_subschemeι (I W : X.IdealSheafData) :
    Set.range (((I.comap W.subschemeι).subschemeι ≫ W.subschemeι).base) =
      (W.support : Set X) ∩ (I.support : Set X) := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.IdealSheafData.range_subschemeι]
  have := Scheme.IdealSheafData.support_comap I W.subschemeι
  rw [this]
  have hr : Set.range W.subschemeι = (W.support : Set X) := Scheme.IdealSheafData.range_subschemeι W
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hr ▸ ⟨y, rfl⟩, hy⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨y, rfl⟩ : x ∈ Set.range W.subschemeι := hr ▸ hx
    exact ⟨y, hx', rfl⟩


/-- **(Stacks 02OQ / 02OS / 0B6Y: restriction of a section to an integral subscheme).**  If `z`
is not in the zero locus of the section `t` of the invertible sheaf `M`, then on the integral
closed subscheme `Z = closure {z}` the restriction of `t` is a nonzerodivisor, so cuts out an
effective Cartier divisor `Dv` on `Z` with `M|_Z ≅ 𝒪_Z(Dv)`, whose underlying set is `Z ∩ Z(t)`. -/
theorem exists_effectiveCartier_of_section (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (t : Γ(M, ⊤)) (z : X)
    (hz : z ∉ zeroSupp M t) :
    ∃ Dv : (Stacks.Chow.integralComponentAt z).subscheme.IdealSheafData,
      Stacks.Divisors.IsEffectiveCartierDivisor Dv ∧
      Nonempty ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt z).subschemeι).obj M ≅
        (Stacks.Divisors.invertibleSheaf Dv : (Stacks.Chow.integralComponentAt z).subscheme.Modules)) ∧
      Set.range (Dv.subschemeι ≫ (Stacks.Chow.integralComponentAt z).subschemeι).base =
        closure {z} ∩ zeroSupp M t := by
  have hW : IsIntegral (Stacks.Chow.integralComponentAt z).subscheme :=
    Stacks.Chow.isIntegral_integralComponentAt z
  have hle : ¬ Stacks.Divisors.zeroScheme X M t ≤ Stacks.Chow.integralComponentAt z := by
    intro h
    apply hz
    have h1 := Scheme.IdealSheafData.support_antitone h
    have h2 : z ∈ ((Stacks.Chow.integralComponentAt z).support : Set X) := by
      rw [Stacks.Chow.coe_support_integralComponentAt]; exact subset_closure rfl
    exact h1 h2
  obtain ⟨hcart, hiso⟩ := iso_comap_zeroScheme M t _ hW hle
  refine ⟨_, hcart, hiso, ?_⟩
  rw [range_comap_subschemeι, Stacks.Chow.coe_support_integralComponentAt]
  rfl

theorem arith_aux (a b : WithBot ℕ∞) (n : ℕ) (key : a + b = ((n + 1 : ℕ) : WithBot ℕ∞))
    (hle : a ≤ 1) : (n : WithBot ℕ∞) ≤ b := by
  induction a using WithBot.recBotCoe with
  | bot => rw [WithBot.bot_add] at key; exact absurd key WithBot.bot_ne_coe
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => rw [WithBot.add_bot] at key; exact absurd key WithBot.bot_ne_coe
    | coe b =>
      rw [← WithBot.coe_add] at key
      have key' : a + b = ((n + 1 : ℕ) : ℕ∞) := WithBot.coe_injective key
      have hle' : a ≤ 1 := by exact_mod_cast hle
      have ha : a ≠ ⊤ := ne_top_of_le_ne_top ENat.one_ne_top hle'
      have hb : b ≠ ⊤ := by
        rintro rfl
        rw [add_top] at key'
        exact ENat.top_ne_coe _ key'
      lift a to ℕ using ha
      lift b to ℕ using hb
      have h1 : a + b = n + 1 := by exact_mod_cast key'
      have h2 : a ≤ 1 := by exact_mod_cast hle'
      have : n ≤ b := by omega
      exact_mod_cast this

theorem dim_cartier_aux (k : Type u) [Field k] (S : Scheme.{u}) [IsIntegral S]
    (g : S ⟶ Spec (.of k)) [LocallyOfFiniteType g] (D : S.IdealSheafData)
    [hD : Stacks.Divisors.IsEffectiveCartierDivisor D] (hne : Nonempty D.subscheme) (n : ℕ)
    (hdim : topologicalKrullDim S = ((n + 1 : ℕ) : WithBot ℕ∞)) :
    (n : WithBot ℕ∞) ≤ topologicalKrullDim D.subscheme := by
  haveI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian g
  have hprin : Stacks.Divisors.IsLocallyPrincipal D := by
    intro x
    obtain ⟨U, hU, hxU, f, hf, hgen⟩ :=
      Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor D hD x
    exact ⟨⟨U, hU⟩, hxU, ⟨f, hgen⟩⟩
  have hnetop : D ≠ ⊤ := by
    intro h
    obtain ⟨y⟩ := hne
    have h1 : D.subschemeι y ∈ (D.support : Set S) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨y, rfl⟩
    have hs : D.support = ⊥ := by rw [h]; simp
    rw [hs] at h1
    simp at h1
  obtain ⟨x, hx, hle⟩ := Stacks.Divisors.exists_mem_support_ringKrullDim_stalk_le_one D hprin hnetop
  let P : PrimeSpectrum (S.presheaf.stalk x) := ⊥
  have key := Stacks.Algebraization.ringKrullDim_quotient_add_dimClosureAt k g x P
  -- the point of the prime `⊥` is the generic point
  have hgen : S.fromSpecStalk x P ∈ genericPoints S := by
    refine Stacks.Chow.mem_genericPoints_fromSpecStalk_of_mem_minimalPrimes x ?_
    exact ⟨⟨inferInstance, le_rfl⟩, fun q _ _ => bot_le⟩
  have hdimv : Stacks.Algebraization.dimClosureAt S (S.fromSpecStalk x P) = topologicalKrullDim S := by
    have hc : closure ({S.fromSpecStalk x P} : Set S) = Set.univ := by
      have h1 : closure ({S.fromSpecStalk x P} : Set S) ∈ irreducibleComponents S := hgen
      rw [irreducibleComponents_eq_singleton] at h1
      exact h1
    unfold Stacks.Algebraization.dimClosureAt
    rw [hc]
    exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ S).isHomeomorph)
  have hquot : ringKrullDim (S.presheaf.stalk x ⧸ P.asIdeal) =
      ringKrullDim (S.presheaf.stalk x) := by
    exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)
  rw [hdimv, hquot, hdim] at key
  have hsub : Stacks.Algebraization.dimClosureAt S x ≤ topologicalKrullDim D.subscheme := by
    have hr : Set.range D.subschemeι = (D.support : Set S) := Scheme.IdealSheafData.range_subschemeι D
    have hcl : closure ({x} : Set S) ⊆ Set.range D.subschemeι := by
      rw [hr]
      exact closure_minimal (Set.singleton_subset_iff.2 hx) D.support.isClosed
    unfold Stacks.Algebraization.dimClosureAt
    calc topologicalKrullDim (closure ({x} : Set S))
        ≤ topologicalKrullDim (Set.range D.subschemeι) :=
          (Topology.IsEmbedding.inclusion hcl).isInducing.topologicalKrullDim_le
      _ = topologicalKrullDim D.subscheme :=
          (Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion D.subschemeι).symm
  refine le_trans ?_ hsub
  exact arith_aux _ _ n key hle
/-- **(Krull's Hauptidealsatz + dimension theory of varieties).**  A nonempty effective Cartier
divisor `Dv` on the integral closed subscheme `closure {z}` of a proper `k`-scheme, of dimension
`s + 1`, has dimension exactly `s`.  The `≤` half is
`topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper`; for `≥`, a point `x`
of `Dv` with `dim 𝒪_{Z,x} ≤ 1` exists (`exists_mem_support_ringKrullDim_stalk_le_one`) and the
dimension formula `dim 𝒪_{Z,x} + dim {x}‾ = dim Z` gives `dim {x}‾ ≥ s`. -/
theorem topologicalKrullDim_effectiveCartier_eq (f : X ⟶ Spec (.of k)) [IsProper f] (s : ℕ)
    (z : X) (hz : height z = (s + 1 : ℕ))
    (Dv : (Stacks.Chow.integralComponentAt z).subscheme.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor Dv] (hne : Nonempty Dv.subscheme) :
    topologicalKrullDim Dv.subscheme = (s : WithBot ℕ∞) := by
  haveI := Stacks.Chow.isIntegral_integralComponentAt z
  have hdim : topologicalKrullDim (Stacks.Chow.integralComponentAt z).subscheme =
      ((s + 1 : ℕ) : WithBot ℕ∞) := by
    rw [KLOS.topologicalKrullDim_integralComponentAt, hz]; rfl
  haveI : LocallyOfFiniteType ((Stacks.Chow.integralComponentAt z).subschemeι ≫ f) :=
    inferInstance
  refine le_antisymm ?_ (dim_cartier_aux k (Stacks.Chow.integralComponentAt z).subscheme
    ((Stacks.Chow.integralComponentAt z).subschemeι ≫ f) Dv hne s hdim)
  exact topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k f
    (Stacks.Chow.integralComponentAt z).subschemeι s hdim.le Dv


end

end KLOS.P648.Step

end
