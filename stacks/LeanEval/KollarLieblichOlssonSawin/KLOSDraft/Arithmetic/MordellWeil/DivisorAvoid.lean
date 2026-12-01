module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.AmpleCut
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Image
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.SectionMeets
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.VanishingImage
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionEquality
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowRank

set_option maxSynthPendingDepth 3

/-!
# A divisor missing a proper abelian subvariety

From a surjective homomorphism `q : B ⟶ Q` onto an abelian variety of positive dimension killing
`B'`, pull back a section `t` of an ample power on `Q` with `t(0) ≠ 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.JacSurj

attribute [local instance] Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule

section Scheme

variable {Y Z : Scheme.{u}}

theorem mem_zeroSetOf_iff_support (M : Z.Modules)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 M] (s : Γ(M, ⊤)) (x : Z) :
    x ∈ KLOS.zeroSetOf M s ↔ x ∈ ((Stacks.Divisors.zeroScheme Z M s).support : Set Z) := by
  have := AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M s x
  simp only [KLOS.zeroSetOf, Set.mem_compl_iff, this, not_not]
  rfl

theorem mem_zeroSetOf_pullback (q : Y ⟶ Z) (N : Z.Modules)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 N] (t : Γ(N, ⊤))
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 ((Scheme.Modules.pullback q).obj N)]
    (y : Y) :
    y ∈ KLOS.zeroSetOf ((Scheme.Modules.pullback q).obj N) (pullbackGlobalSections q N t) ↔
      q y ∈ KLOS.zeroSetOf N t := by
  rw [mem_zeroSetOf_iff_support, mem_zeroSetOf_iff_support,
    Stacks.Divisors.zeroScheme_pullback q N t, Scheme.IdealSheafData.support_comap]
  rfl

end Scheme

variable (F : Type u) [Field F]

/-- **A divisor missing `B'`, from a quotient.** -/
theorem divisor_from_quotient [CharZero F] (B : Over (Spec (.of F))) [GrpObj B]
    [IsCommMonObj B] [IsAbelianVariety F B] (g : ℕ) (hg : 1 ≤ g)
    (hdim : topologicalKrullDim B.left = g)
    (Q : Over (Spec (.of F))) [GrpObj Q] [IsAbelianVariety F Q] (q : B ⟶ Q)
    (hq : Function.Surjective q.left) (hQ : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Q.left)
    (B' : Over (Spec (.of F))) (i : B' ⟶ B)
    (hkill : i.left ≫ q.left = B'.hom ≫ (η[Q].left : Spec (.of F) ⟶ Q.left)) :
    ∃ (M : B.left.Modules)
      (_ : SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M) (u : Γ(M, ⊤)),
      Disjoint (KLOS.zeroSetOf M u) (Set.range i.left) ∧
        ((g - 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (KLOS.zeroSetOf M u) := by
  obtain ⟨N, hNi, hNa⟩ := Stacks.Groupoids.exists_isAmple_of_isAbelianVariety Q
  let pt : Q.left := (η[Q].left : Spec (.of F) ⟶ Q.left) (genericPoint (Spec (.of F)))
  obtain ⟨n, hn, t, U, hU, hpt, -⟩ := Stacks.Ample.IsAmple.exists_affine_nonvanishingLocus Q.left N hNa pt
  haveI : Stacks.Ample.IsInvertibleModule Q.left (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)) :=
    inferInstance
  haveI : SheafOfModules.IsInvertible Q.left.presheaf Q.left.ringCatSheaf.2
      (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)) := inferInstance
  haveI : SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2
      ((Scheme.Modules.pullback q.left).obj (Stacks.Ample.tensorPowModule Q.left N (n : ℤ))) := inferInstance
  have hdisj : Disjoint (KLOS.zeroSetOf ((Scheme.Modules.pullback q.left).obj (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)))
      (pullbackGlobalSections q.left (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)) t)) (Set.range i.left) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y, rfl⟩
    rw [mem_zeroSetOf_pullback] at hx
    apply hx
    have h1 : q.left (i.left y) = pt := by
      have := congrArg (fun k => k y) (show (i.left ≫ q.left) = _ from hkill)
      simp only [Scheme.Hom.comp_apply] at this
      rw [this]
      show (η[Q].left : Spec (.of F) ⟶ Q.left) (B'.hom y) = _
      rw [Subsingleton.elim (B'.hom y) (genericPoint (Spec (.of F)))]
    rw [h1, ← hU]
    exact hpt
  refine ⟨(Scheme.Modules.pullback q.left).obj (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)), inferInstance,
    pullbackGlobalSections q.left (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)) t, hdisj, ?_⟩
  have hLamp : Stacks.Ample.IsAmple Q.left (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)) :=
    KLOS.Link.Lift.isAmple_tensorPowModule N hNa (by omega)
  haveI : IsProper Q.hom := inferInstance
  haveI : IsIntegral Q.left := GeometricallyIntegral.isIntegral_of_subsingleton Q.hom
  haveI : IsIntegral B.left := GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  -- nonvanishing somewhere
  obtain ⟨x0, hx0⟩ := hq pt
  have hu0 : pullbackGlobalSections q.left (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)) t ≠ 0 := by
    intro h0
    have : x0 ∈ KLOS.zeroSetOf ((Scheme.Modules.pullback q.left).obj (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)))
        (pullbackGlobalSections q.left (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)) t) := by
      unfold KLOS.zeroSetOf; rw [h0]; simp
    rw [mem_zeroSetOf_pullback, hx0] at this
    exact this (by rw [← hU]; exact hpt)
  -- nonempty
  obtain ⟨z, hz, -⟩ := KLOS.Gen.section_meets Q.hom (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)) hLamp t Set.univ isClosed_univ
    (IrreducibleSpace.isIrreducible_univ Q.left) (by
      rw [(Homeomorph.Set.univ Q.left).isHomeomorph.topologicalKrullDim_eq]; exact hQ)
  obtain ⟨x1, rfl⟩ := hq z
  have hx1 : x1 ∈ KLOS.zeroSetOf ((Scheme.Modules.pullback q.left).obj (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)))
      (pullbackGlobalSections q.left (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)) t) := by
    rw [mem_zeroSetOf_pullback]; exact hz
  haveI : Nonempty (Stacks.Divisors.zeroScheme B.left ((Scheme.Modules.pullback q.left).obj (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)))
      (pullbackGlobalSections q.left (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)) t)).subscheme := by
    rw [mem_zeroSetOf_iff_support, ← Scheme.IdealSheafData.range_subschemeι] at hx1
    obtain ⟨w, -⟩ := hx1
    exact ⟨w⟩
  have hsub := Stacks.Chow.topologicalKrullDim_zeroScheme_eq_of_ne_zero (f := B.hom)
    ((Scheme.Modules.pullback q.left).obj (Stacks.Ample.tensorPowModule Q.left N (n : ℤ))) _ hu0 (d := g - 1) (by
      rw [hdim, Nat.sub_add_cancel hg])
  rw [Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion
    (Stacks.Divisors.zeroScheme B.left ((Scheme.Modules.pullback q.left).obj (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)))
      (pullbackGlobalSections q.left (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)) t)).subschemeι] at hsub
  have hset : Set.range (Stacks.Divisors.zeroScheme B.left ((Scheme.Modules.pullback q.left).obj (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)))
      (pullbackGlobalSections q.left (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)) t)).subschemeι.base = KLOS.zeroSetOf
      ((Scheme.Modules.pullback q.left).obj (Stacks.Ample.tensorPowModule Q.left N (n : ℤ))) (pullbackGlobalSections q.left (Stacks.Ample.tensorPowModule Q.left N (n : ℤ)) t) := by
    ext x
    rw [mem_zeroSetOf_iff_support, ← Scheme.IdealSheafData.range_subschemeι]
  rw [hset] at hsub
  exact hsub.ge


end KLOS.MordellWeil.JacSurj

end
