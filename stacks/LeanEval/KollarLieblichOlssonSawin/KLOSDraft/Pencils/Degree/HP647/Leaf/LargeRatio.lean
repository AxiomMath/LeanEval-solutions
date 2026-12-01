module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsSep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.RankCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.LargeRatioCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.LargeRatioLink
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes.CMDim

set_option maxSynthPendingDepth 3

/-!
# `V_p(nD)` is mobile and has image of dimension `≥ 2` for `n ≫ 0` (Stacks 0FD5)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {D : Div X}

/-- A closed point of a variety of dimension `≥ 2` is not a codimension-one point. -/
theorem closed_ne_codimOne {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [LocallyOfFiniteType f]
    (hdim : 2 ≤ topologicalKrullDim X) {z : X} (hz : IsClosed ({z} : Set X)) (y : CodimOne X) :
    y.1 ≠ z := by
  rintro h
  have hform := KLOS.Bertini.CM.dim_closure_add_coheight f z
  rw [hz.closure_eq] at hform
  have h0 : topologicalKrullDim ({z} : Set X) = 0 := by
    haveI : Subsingleton ({z} : Set X) := (Set.subsingleton_singleton (a := z)).coe_sort
    haveI : Nonempty ({z} : Set X) := ⟨⟨z, rfl⟩⟩
    exact topologicalKrullDim_eq_zero_of_discreteTopology_nonempty
  have h1 : (Order.coheight z : ℕ∞) = 1 := by
    have := y.2
    rw [h] at this
    exact this
  rw [h0, h1] at hform
  rw [← hform] at hdim
  norm_num at hdim

theorem trdeg_intermediate_mono {K : Type u} [Field K] [Algebra κ K] {A B : IntermediateField κ K}
    (h : A ≤ B) : Algebra.trdeg κ A ≤ Algebra.trdeg κ B :=
  trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion_injective h)

theorem trdeg_ratioField_mono {E : Div X} {V W : Submodule κ (L κ E)} (h : V ≤ W) :
    Algebra.trdeg κ (ratioField V) ≤ Algebra.trdeg κ (ratioField W) := by
  have h' : ratioField V ≤ ratioField W := by
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro x ⟨a, ha, b, hb, hb0, rfl⟩
    exact ⟨a, h ha, b, h hb, hb0, rfl⟩
  exact trdeg_le_of_injective (IntermediateField.inclusion h') (IntermediateField.inclusion_injective h')


section Sub

variable [IsNormal X] [hOD : Stacks.Ample.IsInvertibleModule X (OD D)] (hD : D.IsLocPrincipal)
  (hmodel : ∀ m : ℕ, 1 ≤ m → VeryAmpleModel S (m • D)) (z : X) (hz : IsClosed ({z} : Set X))

/-- Mobility of `V_z(mD)` for `m ≫ 0`: no fixed component. -/
theorem exists_theta_mobile
    (hdim : 2 ≤ topologicalKrullDim X) :
    ∃ m₀ : ℕ, ∀ (m : ℕ) (hm : 1 ≤ m), m₀ ≤ m → ∀ y : CodimOne X,
      ∃ v, ((theta hD hmodel z hz m hm v : L κ (m • D)) : X.functionField) ≠ 0 ∧
        y.1 ∉ (divisorOf ((theta hD hmodel z hz m hm v : L κ (m • D)) : X.functionField) +
          m • D).supp := by
  haveI : IsProper S.g := isProper_of_isProjectiveHom S.isProjective
  obtain ⟨m₀, h⟩ := exists_theta_nonvanishing hD hmodel (z := z) (hz := hz)
  refine ⟨m₀, fun m hm hmm y => ?_⟩
  obtain ⟨v, hv⟩ := h m hm hmm y.1 (closed_ne_codimOne (f := S.g) hdim hz y)
  have hv0 : theta hD hmodel z hz m hm v ≠ 0 := fun h0 => hv (h0 ▸ Submodule.zero_mem _)
  refine ⟨v, fun h0 => hv0 (Subtype.ext h0), fun hs => hv ?_⟩
  exact ((hmodel m hm).toSheafModel.mem_vanishAt_iff_mem_supp y.1 hv0).mpr hs

/-- **Image dimension of `V_z(mD)`** (Stacks 0FD5, immersion of `X ∖ {z}`): for `m ≫ 0` the ratios of
the sections `θ(V_m)` generate a field of transcendence degree `≥ 2` over `κ`. -/
theorem exists_theta_trdeg (hc : IsConstantField X κ)
    (hdim : 2 ≤ topologicalKrullDim X) :
    ∃ m₀ : ℕ, ∀ (m : ℕ) (hm : 1 ≤ m), m₀ ≤ m →
      2 ≤ Algebra.trdeg κ (ratioField (LinearMap.range (theta hD hmodel z hz m hm))) := by
  classical
  haveI : IsProper S.g := isProper_of_isProjectiveHom S.isProjective
  haveI : LocallyOfFiniteType S.g := inferInstance
  have hamp := isAmple_OD hD hmodel
  obtain ⟨n₀, hn₀⟩ := Stacks.SectionsVanishingOnSubscheme.exists_bound_generatesOffSupport_and_isImmersion
    κ S.g (ptIdeal z hz) hamp
  obtain ⟨m₁, h₁⟩ := exists_theta_nonvanishing hD hmodel (z := z) (hz := hz)
  refine ⟨max (max n₀.toNat m₁) 1, fun m hm hmm => ?_⟩
  have hmn : n₀ ≤ (m : ℤ) := by
    have : n₀.toNat ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmm
    omega
  have hm₁ : m₁ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmm
  obtain ⟨hgen, himmall⟩ := hn₀ (m : ℤ) hmn
  have hηz : genericPoint X ≠ z := by
    intro hη
    have hcl : closure ({genericPoint X} : Set X) = Set.univ := (genericPoint_spec X).def
    rw [hη, hz.closure_eq] at hcl
    haveI : Subsingleton X := ⟨fun a b => by
      have ha : a ∈ ({z} : Set X) := hcl ▸ Set.mem_univ a
      have hb : b ∈ ({z} : Set X) := hcl ▸ Set.mem_univ b
      rw [Set.mem_singleton_iff] at ha hb
      rw [ha, hb]⟩
    have h0 : topologicalKrullDim X = 0 := topologicalKrullDim_eq_zero_of_subsingleton
    rw [h0] at hdim
    exact absurd hdim (by norm_num)
  obtain ⟨v, hv⟩ := h₁ m hm hm₁ (genericPoint X) hηz
  have hv0 : theta hD hmodel z hz m hm v ≠ 0 := fun h0 => hv (h0 ▸ Submodule.zero_mem _)
  haveI : Nontrivial (Stacks.SectionsVanishingOnSubscheme.vanishingSections κ S.g (ptIdeal z hz)
      (OD D) (m : ℤ)) := ⟨⟨v, 0, fun h0 => hv0 (by rw [h0, map_zero])⟩⟩
  haveI : FiniteDimensional κ (Stacks.SectionsVanishingOnSubscheme.vanishingSections κ S.g
      (ptIdeal z hz) (OD D) (m : ℤ)) := by
    haveI := (hmodel m hm).toSheafModel.finiteDimensional
    exact Module.Finite.of_injective (theta hD hmodel z hz m hm) (theta_injective hD hmodel m hm)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Module.finrank κ (Stacks.SectionsVanishingOnSubscheme.vanishingSections
      κ S.g (ptIdeal z hz) (OD D) (m : ℤ)) = N + 1 :=
    Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  let b := Module.finBasisOfFinrankEq κ _ hN
  have himm := (Stacks.SectionsVanishingOnSubscheme.isImmersion_iff_isImmersion_toProjectiveSpaceOver
    κ S.g b hgen).1 (himmall N b).1
  have hη : genericPoint X ∈ Stacks.SectionsVanishingOnSubscheme.openComplement (ptIdeal z hz) := by
    show genericPoint X ∉ ((ptIdeal z hz).support : Set X)
    rw [coe_support_ptIdeal]; exact hηz
  obtain ⟨i, hη', htr⟩ := exists_two_le_trdeg_ratios κ S.g (ptIdeal z hz) b hgen S.compat hdim himm hη
  refine htr.trans ((trdeg_intermediate_mono ?_))
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨j, rfl⟩
  have hrel := HP647.Leaf.theta_ratio_germ hD hmodel z hz hc m hm b i j hη'
  have hbi : ((theta hD hmodel z hz m hm (b i) : L κ (m • D)) : X.functionField) ≠ 0 := by
    intro h0
    have : theta hD hmodel z hz m hm (b i) = 0 := Subtype.ext h0
    exact b.ne_zero i (theta_injective hD hmodel m hm (by rw [this, map_zero]))
  refine IntermediateField.subset_adjoin κ _ ⟨theta hD hmodel z hz m hm (b j), ⟨b j, rfl⟩, _,
    ⟨b i, rfl⟩, hbi, ?_⟩
  rw [eq_div_iff hbi]
  exact hrel

/-- The sections `θ(V_m)` lie in any `V ⊆ L κ (m D)` cut out by vanishing at `z`. -/
theorem range_theta_le (m : ℕ) (hm : 1 ≤ m) (V : Submodule κ (L κ (m • D)))
    (hV : ∀ s : L κ (m • D), s ∈ V ↔
      (s : X.functionField) = 0 ∨ z ∈ (divisorOf (s : X.functionField) + m • D).supp) :
    LinearMap.range (theta hD hmodel z hz m hm) ≤ V := by
  rintro _ ⟨v, rfl⟩
  rw [hV]
  by_cases h0 : theta hD hmodel z hz m hm v = 0
  · left; rw [h0]; rfl
  · right
    exact ((hmodel m hm).toSheafModel.mem_vanishAt_iff_mem_supp z h0).mp
      (theta_mem_vanishAt hD hmodel m hm v)

include hD hmodel hz in
/-- **Summary** (for `m ≫ 0`): the subspace `V_z(mD)` has image of dimension `≥ 2` and no fixed
component. -/
theorem exists_large_V (hc : IsConstantField X κ)
    (hdim : 2 ≤ topologicalKrullDim X) :
    ∃ m₀ : ℕ, ∀ (m : ℕ) (hm : 1 ≤ m), m₀ ≤ m → ∀ (V : Submodule κ (L κ (m • D)))
      (hV : ∀ s : L κ (m • D), s ∈ V ↔
        (s : X.functionField) = 0 ∨ z ∈ (divisorOf (s : X.functionField) + m • D).supp),
      2 ≤ Algebra.trdeg κ (ratioField V) ∧ ∀ y : CodimOne X, ∃ s ∈ V,
        (s : X.functionField) ≠ 0 ∧ y.1 ∉ (divisorOf (s : X.functionField) + m • D).supp := by
  obtain ⟨m₁, h₁⟩ := exists_theta_trdeg hD hmodel z hz hc hdim
  obtain ⟨m₂, h₂⟩ := exists_theta_mobile hD hmodel z hz hdim
  refine ⟨max m₁ m₂, fun m hm hmm V hV => ⟨?_, fun y => ?_⟩⟩
  · exact (h₁ m hm (le_trans (le_max_left _ _) hmm)).trans
      (trdeg_ratioField_mono (range_theta_le hD hmodel z hz m hm V hV))
  · obtain ⟨v, hv0, hvy⟩ := h₂ m hm (le_trans (le_max_right _ _) hmm) y
    exact ⟨_, range_theta_le hD hmodel z hz m hm V hV ⟨v, rfl⟩, hv0, hvy⟩

end Sub

section Family

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- **Family form**: for `D` locally principal with all `n • D` very ample and a closed point `p`,
for `n ≫ 0` the subspace `V_p(n D)` has image dimension `≥ 2` and no fixed component. -/
theorem exists_large_family (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (D : Div X) (hD : D.IsLocPrincipal)
    (hE : ∀ n : ℕ, 1 ≤ n → Nonempty (VeryAmpleModel S (n • D)))
    (p : X) (hp : IsClosed ({p} : Set X)),
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n →
      ∀ V : Submodule k (L k (n • D)), (∀ s : L k (n • D),
        s ∈ V ↔ (s : X.functionField) = 0 ∨
          p ∈ (divisorOf (s : X.functionField) + n • D).supp) → RatioTrdeg V := by
  letI := functionFieldAlgebra f
  intro S D hD hE p hp
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI := OD_isInvertibleModule hD
  have hc : IsConstantField X k := KLOS.Pdeg.isConstantField_of_npVar' hX
  have hmodel : ∀ m : ℕ, 1 ≤ m → VeryAmpleModel S (m • D) := fun m hm => (hE m hm).some
  obtain ⟨m₀, h⟩ := exists_large_V hD hmodel p hp hc hdim
  exact ⟨max m₀ 1, fun n hn hn1 V hV => h n hn1 (le_trans (le_max_left _ _) hn) V hV⟩

end Family

end KLOS.HP647.Leaf

end
