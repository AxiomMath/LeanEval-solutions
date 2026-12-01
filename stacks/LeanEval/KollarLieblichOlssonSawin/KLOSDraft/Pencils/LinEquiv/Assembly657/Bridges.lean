module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.TPencil
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SpecialFibreDimension
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeDimension

set_option maxSynthPendingDepth 3

/-!
# Bridge facts for the assembly of book 6.5.5 / 6.5.7 (cluster P-lin)

Small facts connecting the valuation-theoretic `algTPencil F` / `pencilBase F` with the
topological notions (`IsTPencilWith`, `InGeneralPosition`), plus divisor bookkeeping.
All declarations are proved (relying on the P-core nodes `isTPencilWith_pTPencil`, `exists_singLocus` and
the Stacks dimension formula).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- `ofSet` is additive on disjoint unions. -/
theorem Div.ofSet_union_of_disjoint {A D : Set (CodimOne X)} (h : Disjoint A D) :
    Div.ofSet (A ∪ D) = Div.ofSet A + Div.ofSet D := by
  funext y
  simp only [Div.ofSet, Pi.add_apply, Set.mem_union]
  by_cases hA : y ∈ A
  · have : y ∉ D := fun hD => Set.disjoint_left.mp h hA hD
    simp [hA, this]
  · by_cases hD : y ∈ D <;> simp [hA, hD]

/-- Cancel a summand. -/
theorem LinEquiv.add_cancel {a b c d : Div X} (h : LinEquiv X (a + c) (b + d))
    (h' : LinEquiv X c d) : LinEquiv X a b := by
  unfold LinEquiv at *
  have := IsPrincipal.sub h h'
  rwa [show a + c - (b + d) - (c - d) = a - b by abel] at this

/-- Book 6.4.5 consequence: a codimension-one point `y` in general position (with `height ≥ 1`)
lies in no member. -/
theorem not_mem_of_inGeneralPosition {𝒟 : Set (Set (CodimOne X))} {B : Set X} {y : CodimOne X}
    (hy1 : 1 ≤ height y.1) (h : InGeneralPosition 𝒟 B y.1) {D : Set (CodimOne X)} (hD : D ∈ 𝒟) :
    y ∉ D := fun hyD =>
  h.1 hy1 D hD (Set.mem_biUnion hyD (subset_closure rfl))

/-- A prime divisor of `X` (`dim X = d + 1`, `d ≥ 1`) has positive dimension, i.e. its generic point
has `height ≥ 1` (so the general-position condition of 6.4.5 is not vacuous for it). -/
theorem one_le_height_codimOne (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (y : CodimOne X) : 1 ≤ height y.1 := by
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI := hX.irreducible
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  by_contra hlt
  have h0 : height y.1 = 0 := by
    rw [not_le] at hlt; exact ENat.lt_one_iff_eq_zero.mp hlt
  have hmin : IsMin y.1 := Order.height_eq_zero.mp h0
  have hsub : (closure {y.1} : Set X) ⊆ {y.1} := fun b hb => by
    have hsp : y.1 ⤳ b := specializes_iff_mem_closure.mpr hb
    have hle : b ≤ y.1 := hsp
    exact (hsp.antisymm (hmin hle)).eq.symm
  haveI : IsDominant f := ⟨by
    have : Set.range f.base = Set.univ :=
      Set.eq_univ_of_forall fun p => ⟨genericPoint X, Subsingleton.elim _ _⟩
    rw [DenseRange, this]; exact dense_univ⟩
  obtain ⟨n, hn, hrk⟩ := Stacks.Chow.relativeDimension_drop_eq_localDimension
    (Scheme.isUniversallyCatenary_spec_of_field k) (Stacks.Chow.fieldDimensionFunction k) f y.1
  have hηd := Stacks.Chow.topologicalKrullDim_closure_singleton_eq k f (genericPoint X)
  have hyd := Stacks.Chow.topologicalKrullDim_closure_singleton_eq k f y.1
  have hsubs : Subsingleton (closure {y.1} : Set X) :=
    ⟨fun a b => Subtype.ext ((hsub a.2).trans (hsub b.2).symm)⟩
  haveI : Nonempty (closure {y.1} : Set X) := ⟨⟨y.1, subset_closure rfl⟩⟩
  have hy0 : topologicalKrullDim (closure {y.1} : Set X) = 0 := by
    haveI : Subsingleton (TopologicalSpace.IrreducibleCloseds (closure {y.1} : Set X)) :=
      ⟨fun a b => TopologicalSpace.IrreducibleCloseds.ext <| by
        obtain ⟨qa, hqa⟩ := a.isIrreducible.nonempty
        obtain ⟨qb, hqb⟩ := b.isIrreducible.nonempty
        have ha : (a : Set _) = Set.univ :=
          Set.eq_univ_of_forall fun p => by rwa [Subsingleton.elim p qa]
        have hb : (b : Set _) = Set.univ :=
          Set.eq_univ_of_forall fun p => by rwa [Subsingleton.elim p qb]
        rw [ha, hb]⟩
    haveI : Nonempty (TopologicalSpace.IrreducibleCloseds (closure {y.1} : Set X)) :=
      ⟨⟨closure {(⟨y.1, subset_closure rfl⟩ : (closure {y.1} : Set X))},
        isIrreducible_singleton.closure, isClosed_closure⟩⟩
    exact Order.krullDim_eq_zero
  have hunivd : topologicalKrullDim (closure {genericPoint X} : Set X) = topologicalKrullDim X := by
    rw [(genericPoint_spec X).def]
    exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq
  rw [hy0] at hyd
  rw [hunivd, hdX] at hηd
  have hR : ∀ x : X, 0 ≤ Stacks.Chow.relativeDimension
      (Stacks.Chow.fieldChowSituation k).dimensionFunction f x := fun x => by
    unfold Stacks.Chow.relativeDimension
    exact add_nonneg (le_of_eq rfl) (Nat.cast_nonneg _)
  have hn' : Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction f
      (genericPoint X) - Stacks.Chow.relativeDimension
      (Stacks.Chow.fieldChowSituation k).dimensionFunction f y.1 = n := hn
  have e1 : (Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction f
      y.1).toNat = 0 := by exact_mod_cast hyd.symm
  have e2 : (Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction f
      (genericPoint X)).toNat = d + 1 := by exact_mod_cast hηd.symm
  have hn1 : n = 1 := by
    rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, y.2] at hrk
    exact_mod_cast hrk.symm
  have := hR y.1
  have := hR (genericPoint X)
  omega

/-- The algebraic t-pencil of a pencil `F` (`trdeg_k F = 1`) has infinitely many members. -/
theorem algTPencil_infinite (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → (algTPencil F).Infinite := by
  letI := functionFieldAlgebra f
  intro F hF hfin
  have hT : IsTPencilWith (algTPencil F) (pencilBase F) := isTPencilWith_pTPencil hX F hF
  haveI := hX.irreducible
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hZc : IsClosed (⋃ D ∈ algTPencil F, tSupp D) :=
    hfin.isClosed_biUnion fun D hD =>
      (hT.finite_nonempty D hD).1.isClosed_biUnion fun y _ => isClosed_closure
  have hall : closedPoints X ⊆ ⋃ D ∈ algTPencil F, tSupp D := fun x hx => by
    obtain ⟨D, hD, hxD⟩ := hT.cover x hx
    exact Set.mem_biUnion hD hxD
  have huniv : (⋃ D ∈ algTPencil F, tSupp D) = Set.univ :=
    Set.eq_univ_of_univ_subset
      ((closure_closedPoints (X := X)).symm.subset.trans (closure_minimal hall hZc))
  have hη : genericPoint X ∈ ⋃ D ∈ algTPencil F, tSupp D := huniv ▸ Set.mem_univ _
  obtain ⟨D, -, hηD⟩ := Set.mem_iUnion₂.mp hη
  obtain ⟨y, -, hy⟩ := Set.mem_iUnion₂.mp hηD
  have hgen : IsGenericPoint y.1 (Set.univ : Set X) := by
    show closure {y.1} = Set.univ
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec X).def]
    exact closure_minimal (Set.singleton_subset_iff.mpr hy) isClosed_closure
  have : y.1 = genericPoint X := hgen.eq (genericPoint_spec X)
  have hmax : IsMax (genericPoint X) := fun b _ => by
    exact genericPoint_specializes b
  have := y.2
  rw [‹y.1 = _›] at this
  rw [Order.coheight_eq_zero.mpr hmax] at this
  exact absurd this (by simp)

/-- The valuation-theoretic base locus `pencilBase F` equals the base locus `B` of any topological
pencil structure on `algTPencil F` (book 6.3.2: `B = tSupp D ∩ tSupp D'` for general members). -/
theorem pencilBase_eq_of_isTPencilWith (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 →
      ∀ B, IsTPencilWith (algTPencil F) B → pencilBase F = B := by
  letI := functionFieldAlgebra f
  intro F hF B hB
  have hT : IsTPencilWith (algTPencil F) (pencilBase F) := isTPencilWith_pTPencil hX F hF
  obtain ⟨F₁, hF₁, h₁⟩ := hB.inter_eq
  obtain ⟨F₂, hF₂, h₂⟩ := hT.inter_eq
  obtain ⟨D, hD, D', hD', hne⟩ :=
    ((algTPencil_infinite hX F hF).diff (hF₁.union hF₂)).nontrivial
  exact (h₂ D hD.1 D' hD'.1 (fun h => hD.2 (Or.inr h)) (fun h => hD'.2 (Or.inr h)) hne).symm.trans
    (h₁ D hD.1 D' hD'.1 (fun h => hD.2 (Or.inl h)) (fun h => hD'.2 (Or.inl h)) hne)

/-- Distinct members of an algebraic t-pencil have no common component. -/
theorem algTPencil_disjoint (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 →
      ∀ D₁ ∈ algTPencil F, ∀ D₂ ∈ algTPencil F, D₁ ≠ D₂ → Disjoint D₁ D₂ := by
  letI := functionFieldAlgebra f
  intro F _ D₁ h₁ D₂ h₂ hne
  obtain ⟨y₁, -, rfl⟩ := h₁
  obtain ⟨y₂, -, rfl⟩ := h₂
  rw [Set.disjoint_left]
  intro z hz1 hz2
  apply hne
  have hring : pencilRing F y₁.1 = pencilRing F y₂.1 := hz1.2.1.symm.trans hz2.2.1
  have hfib : pencilFibre F y₁ = pencilFibre F y₂ := by
    unfold pencilFibre; rw [hring]
  have hc1 := hz1.2.2
  have hc2 := hz2.2.2
  rw [← hfib] at hc2
  have hcc := hc1.symm.trans hc2
  ext w
  constructor
  · rintro ⟨hv, hr, hc⟩
    refine ⟨hv, hr.trans hring, ?_⟩
    rw [← hfib]
    exact hc.trans hcc
  · rintro ⟨hv, hr, hc⟩
    refine ⟨hv, hr.trans hring.symm, ?_⟩
    rw [← hfib] at hc
    exact hc.trans hcc.symm

/-- The singular locus `W` of `X` has codimension `≥ 2` (normality; closed by excellence), and a
codimension-`≥2` closed set `B ⊄ W` contains a closed regular point (the regular locus of `B`'s
irreducible component through a point outside `W` is open, nonempty, hence contains a closed point:
Jacobson). -/
theorem exists_codimTwo_singular (hX : NPVar X k f) :
    ∃ W : Set X, IsCodimTwo W ∧ ∀ B : Set X, IsCodimTwo B → ¬ B ⊆ W →
      ∃ x ∈ B, IsClosed ({x} : Set X) ∧ IsRegularLocalRing (X.presheaf.stalk x) := by
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  obtain ⟨S, hS, hSreg⟩ := exists_singLocus hX
  refine ⟨S, hS, fun B hB hnB => ?_⟩
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨b, hbB, hbS⟩ := Set.not_subset.mp hnB
  have hSc : IsClosed S := hS.1
  have hne : (B ∩ Sᶜ).Nonempty := ⟨b, hbB, hbS⟩
  have hlc : IsLocallyClosed (B ∩ Sᶜ) := hB.1.isLocallyClosed.inter hSc.isOpen_compl.isLocallyClosed
  obtain ⟨x, ⟨hxB, hxS⟩, hxc⟩ := (jacobsonSpace_iff_locallyClosed.mp ‹_›) _ hne hlc
  exact ⟨x, hxB, hxc, by_contra fun h => hxS (hSreg x h)⟩

end KLOS

end
