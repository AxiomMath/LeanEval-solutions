module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeBasics.Curves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.CartierRestrict

set_option maxSynthPendingDepth 3

/-!
# Chain formula: cutting steps (leaf 2 of `bertini_base_curve`)

`cut_slot0`, `dim_integralComponentAt_eq`, `componentMultiplicity_eq_one_of_field`,
`intersectionNumber_eq_integralComponentAt` are recovered from the (since deleted)
`Hodge/CIBertiniCut.lean` and `Hodge/CIBertiniMult.lean` (commit ca4c95fe4), in namespace
`KLOS.P648.Hodge.BB`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS.P648.Hodge.BB

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]

theorem cut_slot0 {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (s : ℕ)
    (hdimZ : topologicalKrullDim Z ≤ ((s + 1 : ℕ) : WithBot ℕ∞))
    (F : Fin (s + 1) → X.Modules)
    [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (F q)]
    (n : ℕ) (D : Z.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (hDdim : topologicalKrullDim D.subscheme ≤ (s : WithBot ℕ∞))
    (hiso : Nonempty ((Scheme.Modules.pullback i).obj
      (tensorPower X.presheaf X.ringCatSheaf.2 (F 0) (n : ℤ)) ≅
        (Stacks.Divisors.invertibleSheaf D : Z.Modules))) :
    (n : ℤ) * intersectionNumber k f i (s + 1) hdimZ F =
      intersectionNumber k f (D.subschemeι ≫ i) s hDdim (fun t : Fin s => F t.succ) := by
  obtain ⟨e⟩ := hiso
  obtain ⟨N, hN⟩ : ∃ N : Fin (s + 1) → X.Modules,
      N = Function.update F 0 (tensorPower X.presheaf X.ringCatSheaf.2 (F 0) (n : ℤ)) := ⟨_, rfl⟩
  have hNinst : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (N q) := by
    intro q; rw [hN]; exact isInvertible_update F 0 _ q
  have hN0 : N 0 = tensorPower X.presheaf X.ringCatSheaf.2 (F 0) (n : ℤ) :=
    (congrFun hN 0).trans (Function.update_self (0 : Fin (s + 1)) _ F)
  have hNs : (fun t : Fin s => N t.succ) = fun t : Fin s => F t.succ := by
    funext t
    exact (congrFun hN t.succ).trans (Function.update_of_ne (Fin.succ_ne_zero t) _ F)
  have hNiso : (Scheme.Modules.pullback i).obj (N 0) ≅
      (Stacks.Divisors.invertibleSheaf D : Z.Modules) :=
    eqToIso (congrArg (Scheme.Modules.pullback i).obj hN0) ≪≫ e
  haveI := hNinst
  have hBEU := intersectionNumber_eq_of_isEffectiveCartierDivisor k f i s hdimZ N D hDdim hNiso
  have hmul := intersectionNumber_update_tensorPower k f i (s + 1) hdimZ F 0 n
  haveI hUpd : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Function.update F 0 (tensorPower X.presheaf X.ringCatSheaf.2 (F 0) (n : ℤ)) q) :=
    isInvertible_update F 0 _
  have h1 : intersectionNumber k f i (s + 1) hdimZ N =
      intersectionNumber k f i (s + 1) hdimZ
        (Function.update F 0 (tensorPower X.presheaf X.ringCatSheaf.2 (F 0) (n : ℤ))) := by
    subst hN; rfl
  have h2 : intersectionNumber k f (D.subschemeι ≫ i) s hDdim (fun t : Fin s => N t.succ) =
      intersectionNumber k f (D.subschemeι ≫ i) s hDdim (fun t : Fin s => F t.succ) := by
    exact intersectionNumber_eq_of_forall_iso k f _ s hDdim _ _
      (fun q => ⟨eqToIso (congrFun hNs q)⟩)
  rw [← hmul, ← h1, hBEU, h2]


theorem dim_integralComponentAt_eq {Y : Scheme.{u}} (j : Y ⟶ X) [IsClosedImmersion j] (w' : X)
    (hr : Set.range j = closure {w'}) :
    topologicalKrullDim (integralComponentAt w').subscheme = topologicalKrullDim Y := by
  rw [topologicalKrullDim_integralComponentAt, ← topologicalKrullDim_closure_singleton_eq_height,
    ← hr, topologicalKrullDim_range_eq]

theorem componentMultiplicity_eq_one_of_field {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsClosedImmersion j] (ξ : genericPoints Y) (hfield : IsField (Y.presheaf.stalk ξ.1)) :
    componentMultiplicity j ξ = 1 := by
  let R := X.presheaf.stalk (j ξ.1)
  let M := Y.presheaf.stalk ξ.1
  let : Algebra R M := (j.stalkMap ξ.1).hom.toAlgebra
  have hsurj : Function.Surjective (algebraMap R M) := j.stalkMap_surjective ξ.1
  have hsimp : IsSimpleModule R M := by
    let := hfield.toField
    exact isSimpleModule_of_surjective_toField (algebraMap R M) hsurj
  unfold componentMultiplicity
  rw [show Module.length R M = 1 from Module.length_eq_one_iff.mpr hsimp]
  rfl

/-- A closed subscheme `j : Y ⟶ X` with irreducible support `closure {w'}` which is generically
reduced (the stalk at the generic point is a field) has the intersection numbers of the integral
closed subscheme `closure {w'}`. -/
theorem intersectionNumber_eq_integralComponentAt {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsClosedImmersion j] (w' : X) (hr : Set.range j = closure {w'}) (ξ : Y) (hξ : j ξ = w')
    (hfield : IsField (Y.presheaf.stalk ξ)) (d : ℕ) (hY : topologicalKrullDim Y = (d : WithBot ℕ∞))
    (hd' : topologicalKrullDim (integralComponentAt w').subscheme ≤ (d : WithBot ℕ∞))
    (L : Fin d → X.Modules)
    [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)] :
    intersectionNumber k f j d hY.le L =
      intersectionNumber k f (integralComponentAt w').subschemeι d hd' L := by
  classical
  letI : PartialOrder X := Scheme.specializationPartialOrder X
  rw [intersectionNumber_eq_sum_dimComponents k f j d hY.le L]
  have hdimI := dim_integralComponentAt_eq j w' hr
  have hsupp := Stacks.Chow.supp_pushforwardStructureSheaf j
  have hint := isIntegral_integralComponentAt w'
  let W0 : DimIntegralSubscheme ((Scheme.Modules.pushforward j).obj (Stacks.Ample.unitModule Y)) d :=
    ⟨integralComponentAt w', hint, by
      rw [hsupp, hr, coe_support_integralComponentAt], hdimI.trans hY⟩
  have hheight : height w' = d := by
    have := topologicalKrullDim_integralComponentAt w'
    rw [hdimI, hY] at this
    exact_mod_cast this.symm
  have uniq : ∀ W : DimIntegralSubscheme
      ((Scheme.Modules.pushforward j).obj (Stacks.Ample.unitModule Y)) d, W = W0 := by
    intro W
    obtain ⟨W1, hW, hWs, hWd⟩ := W
    have hW1 : integralComponentAt (genericPointOf W1 hW) = W1 := integralComponentAt_genericPointOf W1 hW
    have hgmem : genericPointOf W1 hW ∈ closure {w'} := by
      rw [← hr, ← hsupp]
      exact hWs (by rw [support_eq_closure_genericPointOf W1 hW]; exact subset_closure rfl)
    have hgw : genericPointOf W1 hW = w' := by
      by_contra hne
      have hba : w' ⤳ genericPointOf W1 hW := specializes_iff_mem_closure.mpr hgmem
      have hle : genericPointOf W1 hW ≤ w' := Scheme.le_iff_specializes.mpr hba
      have hlt : genericPointOf W1 hW < w' := lt_of_le_of_ne hle hne
      have h2 : height (genericPointOf W1 hW) = d := by
        have := topologicalKrullDim_integralComponentAt (genericPointOf W1 hW)
        rw [hW1, hWd] at this
        exact_mod_cast this.symm
      have h1 := Order.height_strictMono hlt (by rw [h2]; exact ENat.coe_lt_top d)
      rw [h2, hheight] at h1
      exact lt_irrefl _ h1
    refine Subtype.ext ?_
    show W1 = integralComponentAt w'
    rw [← hgw, hW1]
  rw [finsum_eq_single _ W0 (fun W hW => absurd (uniq W) hW)]
  -- the multiplicity of the unique component is one
  have hirr : IrreducibleSpace Y := by
    have hirr' : IsIrreducible (Set.range j) := by rw [hr]; exact isIrreducible_singleton.closure
    have hne : Nonempty Y := by
      obtain ⟨-, z, -⟩ := hirr'.1
      exact ⟨z⟩
    let _ : PreirreducibleSpace (Set.range j) := Subtype.preirreducibleSpace hirr'.2
    let _ : Nonempty (Set.range j) := hirr'.1.to_subtype
    let _ : IrreducibleSpace (Set.range j) := ⟨‹_›⟩
    exact j.isClosedEmbedding.isEmbedding.toHomeomorph.isOpenEmbedding.irreducibleSpace
  have hξgen : IsGenericPoint ξ (Set.univ : Set Y) := by
    rw [IsGenericPoint, Set.eq_univ_iff_forall]
    intro y
    rw [j.isClosedEmbedding.isEmbedding.toIsInducing.closure_eq_preimage_closure_image,
      Set.image_singleton]
    show j y ∈ closure {j ξ}
    rw [hξ, ← hr]; exact ⟨y, rfl⟩
  have hξmem : ξ ∈ genericPoints Y := by
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff]
    exact hξgen.eq (genericPoint_spec Y)
  have hmult : sheafMultiplicity ((Scheme.Modules.pushforward j).obj (Stacks.Ample.unitModule Y))
      W0.genericPt = 1 := by
    have hgen : W0.genericPt = w' := genericPointOf_integralComponentAt w'
    rw [hgen, ← hξ, sheafMultiplicity_pushforwardStructureSheaf j ⟨ξ, hξmem⟩]
    exact componentMultiplicity_eq_one_of_field j ⟨ξ, hξmem⟩ hfield
  rw [hmult, one_mul]


open KLOS.P648.Hodge (Tj) in
/-- **One cutting step with multiplicity one.** -/
theorem chain_step [IsIntegral X] [IsLocallyNoetherian X] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (t : Γ(L, ⊤)) (e : ℕ) (w w' : X)
    (hw : height w = ((e + 2 : ℕ) : ℕ∞)) (hh : height w' = ((e + 1 : ℕ) : ℕ∞))
    (hwt : w ∉ zeroSupp L t) (hcl : closure {w'} = closure {w} ∩ zeroSupp L t)
    (ξ : (KLOS.P648.Hodge.cutDivisor L t w).subscheme)
    (hξ : ((KLOS.P648.Hodge.cutDivisor L t w).subschemeι ≫
      (integralComponentAt w).subschemeι) ξ = w')
    (hfield : IsField ((KLOS.P648.Hodge.cutDivisor L t w).subscheme.presheaf.stalk ξ))
    (F : Fin (e + 2) → X.Modules)
    [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (F q)] (hF : F 0 = L) :
    intersectionNumber k f (integralComponentAt w).subschemeι (e + 2)
        (KLOS.P648.Hodge.dim_integralComponentAt_eq hw).le F =
      intersectionNumber k f (integralComponentAt w').subschemeι (e + 1)
        (KLOS.P648.Hodge.dim_integralComponentAt_eq hh).le (fun i => F i.succ) := by
  haveI := isIntegral_integralComponentAt w
  set i := (integralComponentAt w).subschemeι with hi
  have hle : ¬ Stacks.Divisors.zeroScheme X L t ≤ integralComponentAt w := by
    intro h
    apply hwt
    have h1 := Scheme.IdealSheafData.support_antitone h
    have h2 : w ∈ ((integralComponentAt w).support : Set X) := by
      rw [coe_support_integralComponentAt]; exact subset_closure rfl
    exact h1 h2
  obtain ⟨hcart, ⟨e0⟩⟩ := KLOS.P648.Step.iso_comap_zeroScheme L t _ inferInstance hle
  haveI : Stacks.Divisors.IsEffectiveCartierDivisor (KLOS.P648.Hodge.cutDivisor L t w) := hcart
  have hdimZ : topologicalKrullDim (integralComponentAt w).subscheme = ((e + 1 + 1 : ℕ) : WithBot ℕ∞) :=
    KLOS.P648.Hodge.dim_integralComponentAt_eq hw
  haveI : Nonempty (KLOS.P648.Hodge.cutDivisor L t w).subscheme := ⟨ξ⟩
  haveI : LocallyOfFiniteType (i ≫ f) := inferInstance
  have hDdim : topologicalKrullDim (KLOS.P648.Hodge.cutDivisor L t w).subscheme = ((e + 1 : ℕ) : WithBot ℕ∞) :=
    topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k (i ≫ f) (KLOS.P648.Hodge.cutDivisor L t w) hcart hdimZ
  have hr : Set.range ((KLOS.P648.Hodge.cutDivisor L t w).subschemeι ≫ i) = closure {w'} := by
    rw [hcl]
    have := KLOS.P648.Step.range_comap_subschemeι (Stacks.Divisors.zeroScheme X L t)
      (integralComponentAt w)
    rw [coe_support_integralComponentAt] at this
    exact this
  have hiso : Nonempty ((Scheme.Modules.pullback i).obj
      (tensorPower X.presheaf X.ringCatSheaf.2 (F 0) ((1 : ℕ) : ℤ)) ≅
        (Stacks.Divisors.invertibleSheaf (KLOS.P648.Hodge.cutDivisor L t w) : (integralComponentAt w).subscheme.Modules)) := by
    subst hF
    exact ⟨(Scheme.Modules.pullback i).mapIso
      (Stacks.SheafOfModules.Invertible.tensorPowerOneIso _ _ _) ≪≫ e0⟩
  have hcut := cut_slot0 f i (e + 1) hdimZ.le F 1 (KLOS.P648.Hodge.cutDivisor L t w) hDdim.le hiso
  rw [Nat.cast_one, one_mul] at hcut
  rw [hcut]
  exact intersectionNumber_eq_integralComponentAt f ((KLOS.P648.Hodge.cutDivisor L t w).subschemeι ≫ i) w' hr ξ hξ hfield (e + 1)
    hDdim (KLOS.P648.Hodge.dim_integralComponentAt_eq hh).le _

section Chain

open KLOS.P648.Hodge (Tj cutDivisor CutChain fam3 cutNum inum Inv)

attribute [local instance] KLOS.P648.Hodge.Inv.isInvertible

variable [IsIntegral X] [IsLocallyNoetherian X]

theorem Tj_succ {L : X.Modules} {d : ℕ} (s : Fin d → Γ(L, ⊤)) (j : ℕ) (hj : j < d) :
    Tj s (j + 1) = Tj s j ∩ zeroSupp L (s ⟨j, hj⟩) := by
  ext x
  simp only [Tj, Set.mem_iInter, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h ⟨j, hj⟩ (by simp)⟩
  · rintro ⟨h1, h2⟩ i hi
    by_cases hij : i.val < j
    · exact h1 i hij
    · have : i = ⟨j, hj⟩ := Fin.ext (by show i.val = j; omega)
      rw [this]; exact h2

theorem chain_height {L : X.Modules} [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    {d : ℕ} {s : Fin (d - 1) → Γ(L, ⊤)} {w : ℕ → X} (hc : CutChain L d s w) (j e : ℕ)
    (hj : j ≤ d - 1) (he : e + j = d + 1) : height (w j) = (e : ℕ∞) := by
  rw [hc.height_eq j hj]
  congr 1
  omega

/-- The step along a `CutChain`. -/
theorem chain_step_at {L : X.Modules} [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    {d : ℕ} {s : Fin (d - 1) → Γ(L, ⊤)} {w : ℕ → X} (hc : CutChain L d s w) (j e : ℕ)
    (hj : j < d - 1) (he : e + 2 + j = d + 1)
    (F : Fin (e + 2) → X.Modules)
    [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (F q)] (hF : F 0 = L) :
    intersectionNumber k f (integralComponentAt (w j)).subschemeι (e + 2)
        (KLOS.P648.Hodge.dim_integralComponentAt_eq (chain_height hc j (e + 2) hj.le he)).le F =
      intersectionNumber k f (integralComponentAt (w (j + 1))).subschemeι (e + 1)
        (KLOS.P648.Hodge.dim_integralComponentAt_eq
          (chain_height hc (j + 1) (e + 1) hj (by omega))).le (fun i => F i.succ) := by
  obtain ⟨ξ, hξ, hfield⟩ := hc.field j hj
  have hcl : closure {w (j + 1)} = closure {w j} ∩ zeroSupp L (s ⟨j, hj⟩) := by
    rw [hc.closure_eq (j + 1) hj, hc.closure_eq j hj.le, Tj_succ s j hj]
  have hwt : w j ∉ zeroSupp L (s ⟨j, hj⟩) := by
    intro hmem
    have hcl' : closure {w j} ⊆ zeroSupp L (s ⟨j, hj⟩) :=
      closure_minimal (Set.singleton_subset_iff.2 hmem)
        (Stacks.Chow.zeroSchemeOfSection X L (s ⟨j, hj⟩)).support.isClosed
    have heq : closure {w (j + 1)} = closure {w j} := by
      rw [hcl]; exact Set.inter_eq_left.2 hcl'
    have h1 := topologicalKrullDim_closure_singleton_eq_height (w (j + 1))
    have h2 := topologicalKrullDim_closure_singleton_eq_height (w j)
    rw [heq, h2, chain_height hc j (e + 2) hj.le he,
      chain_height hc (j + 1) (e + 1) hj (by omega)] at h1
    have : ((e + 2 : ℕ) : ℕ∞) = ((e + 1 : ℕ) : ℕ∞) := by exact_mod_cast h1
    have := Nat.cast_injective this
    omega
  exact chain_step f L (s ⟨j, hj⟩) e (w j) (w (j + 1)) (chain_height hc j (e + 2) hj.le he)
    (chain_height hc (j + 1) (e + 1) hj (by omega)) hwt hcl ξ hξ hfield F hF

/-- At the generic point the integral component is `X` itself. -/
theorem inum_generic {d : ℕ} (hdX : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞)) (y : X)
    (hy : y = genericPoint X) (hh : height y = ((d + 1 : ℕ) : ℕ∞))
    (F : Fin (d + 1) → X.Modules)
    [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (F q)] :
    intersectionNumber k f (integralComponentAt y).subschemeι (d + 1)
        (KLOS.P648.Hodge.dim_integralComponentAt_eq hh).le F =
      intersectionNumber k f (𝟙 X) (d + 1) hdX.le F := by
  subst hy
  have hrange : Set.range (integralComponentAt (genericPoint X)).subschemeι.base = Set.univ := by
    rw [Scheme.IdealSheafData.range_subschemeι, coe_support_integralComponentAt]
    simpa using (genericPoint_spec X).def
  haveI : Surjective (integralComponentAt (genericPoint X)).subschemeι :=
    ⟨fun x => by
      have : x ∈ Set.range (integralComponentAt (genericPoint X)).subschemeι.base := by
        rw [hrange]; trivial
      exact this⟩
  haveI : IsIso (integralComponentAt (genericPoint X)).subschemeι :=
    isIso_of_isClosedImmersion_of_surjective _
  exact AlgebraicGeometry.intersectionNumber_eq_intersectionNumber_id k f
    (integralComponentAt (genericPoint X)).subschemeι (d + 1)
    (KLOS.P648.Hodge.dim_integralComponentAt_eq hh).le hdX.le F

/-- **Chain formula.** -/
theorem chain_formula_proof (d : ℕ) (hd2 : 2 ≤ d)
    (hdX : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞))
    (L : Inv X) (s : Fin (d - 1) → Γ(L.1, ⊤)) (w : ℕ → X) (hc : CutChain L.1 d s w) :
    ∀ P Q : Inv X, cutNum f P.1 Q.1 (w (d - 1)) 1 = inum f (d + 1) hdX.le (fam3 L P Q (d + 1)) := by
  intro P Q
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn1 : n + 1 - 1 = n := rfl
  let Fc : ∀ c : ℕ, Fin (c + 2) → X.Modules := fun c j => (fam3 L P Q (c + 2) j).1
  have claim : ∀ c j (hjc : j + c = n),
      intersectionNumber k f (integralComponentAt (w j)).subschemeι (c + 2)
          (KLOS.P648.Hodge.dim_integralComponentAt_eq
            (chain_height hc j (c + 2) (by omega) (by omega))).le (Fc c) =
        intersectionNumber k f (integralComponentAt (w n)).subschemeι (0 + 2)
          (KLOS.P648.Hodge.dim_integralComponentAt_eq
            (chain_height hc n (0 + 2) (by omega) (by omega))).le (Fc 0) := by
    intro c
    induction c with
    | zero =>
      intro j hjc
      obtain rfl : j = n := by omega
      rfl
    | succ c ih =>
      intro j hjc
      have hF0 : Fc (c + 1) 0 = L.1 := by
        simp [Fc, fam3]
      rw [chain_step_at f hc j (c + 1) (by omega) (by omega) (Fc (c + 1)) hF0]
      refine Eq.trans ?_ (ih (j + 1) (by omega))
      refine intersectionNumber_eq_of_forall_iso k f _ _ _ _ _ (fun q => ⟨eqToIso ?_⟩)
      simp only [Fc, fam3, Fin.val_succ]
      split_ifs <;> first | rfl | (exfalso; omega)
  have h1 := claim n 0 (by omega)
  -- the left side
  have hgen : intersectionNumber k f (integralComponentAt (w 0)).subschemeι (n + 2)
      (KLOS.P648.Hodge.dim_integralComponentAt_eq
        (chain_height hc 0 (n + 2) (by omega) (by omega))).le (Fc n) =
      inum f (n + 1 + 1) hdX.le (fam3 L P Q (n + 1 + 1)) := by
    rw [inum_generic f hdX (w 0) hc.gen (chain_height hc 0 (n + 2) (by omega) (by omega)) (Fc n)]
    rfl
  -- the right side
  have hh : height (w (n + 1 - 1)) = ((1 + 1 : ℕ) : ℕ∞) := chain_height hc n (1 + 1) (by omega) (by omega)
  unfold cutNum
  rw [dif_pos hh, ← hgen, h1]
  refine intersectionNumber_eq_of_forall_iso k f _ _ _ _ _ (fun q => ⟨eqToIso ?_⟩)
  refine Fin.cases ?_ (fun q => ?_) q
  · simp [Fc, fam3]
  · have : q = 0 := Fin.ext (by have := q.2; omega)
    subst this
    simp [Fc, fam3]

end Chain

end KLOS.P648.Hodge.BB

end
