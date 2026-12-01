module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PicRestrictPicU
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelC2
public import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpaceCocycle
public import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpaceSpecialization
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelCart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Principle

set_option maxSynthPendingDepth 3

/-!
# Generic base-change helpers for `KernelExt.lean` (targets `picardGroup_torsion_bc`, ...)

Everything here is stated for abstract schemes and does not mention the definitions of
`KernelExt.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji.BC

/-- Restriction `Pic(ℙᵐ_K) ⟶ Pic(W)` along an open immersion `J : W ⟶ ℙᵐ_K` is surjective. -/
theorem surjective_pullbackPicardHom_of_isOpenImmersion_Pn {K : Type u} [Field K] {m : ℕ}
    {W : Scheme.{u}} (J : W ⟶ Pn K m) [IsOpenImmersion J] :
    Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom J) := by
  intro x
  let V : (Pn K m).Opens := J.opensRange
  let e : W ≅ V.toScheme := J.isoOpensRange
  have he : e.hom ≫ V.ι = J := J.isoOpensRange_hom_ι
  obtain ⟨w, hw⟩ := surjective_pullbackPicardHom_ι_Pn V
    (Stacks.SheafOfModules.pullbackPicardHom e.inv x)
  refine ⟨w, ?_⟩
  rw [← he, Stacks.SheafOfModules.pullbackPicardHom_comp_apply, hw,
    ← Stacks.SheafOfModules.pullbackPicardHom_comp_apply, e.hom_inv_id,
    Stacks.SheafOfModules.pullbackPicardHom_id]
  rfl

/-- **Pic of an open of `ℙᵐ_K` is torsion if the twists pulled back from `ℙᵐ_k` are**: if
`φ : W ⟶ U`, `j : U ⟶ ℙᵐ_k`, `J : W ⟶ ℙᵐ_K` an open immersion and the square over
`ℙᵐ_K ⟶ ℙᵐ_k` commutes, then `Pic U` torsion implies `Pic W` torsion. -/
theorem isOfFinAddOrder_picardGroup_of_openImmersion_Pn {k K : Type u} [Field k] [Field K]
    (g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) {m : ℕ} {U W : Scheme.{u}}
    (j : U ⟶ Pn k m) (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x)
    (J : W ⟶ Pn K m) [IsOpenImmersion J] (φ : W ⟶ U)
    (h : J ≫ (pnIso K m).hom ≫ projectiveSpaceOverMap m g = φ ≫ j ≫ (pnIso k m).hom) :
    ∀ x : W.picardGroup, IsOfFinAddOrder x := by
  intro x
  obtain ⟨w, rfl⟩ := surjective_pullbackPicardHom_of_isOpenImmersion_Pn J x
  obtain ⟨e, rfl⟩ := Stacks.PicardUFD.twistPicardHom_surjective_general K m w
  have h1 : Stacks.SheafOfModules.pullbackPicardHom (pnIso K m).hom
      (Stacks.PicardUFD.projectiveTwistClassHom m (Spec (CommRingCat.of K)) e) =
      Stacks.PicardUFD.twistPicardHom K m e := by
    rw [← Stacks.PicardUFD.pullbackPicardHom_projModelIso_hom_projectiveTwistClassHom K m e]
    have hiso : (pnIso K m).hom = (Stacks.ProjectiveCohomology.projModelIso K m).hom :=
      Stacks.ProjectiveCohomology.projCompare_eq_projModelIso_hom K m
    rw [hiso]
  have h2 : Stacks.PicardUFD.projectiveTwistClassHom m (Spec (CommRingCat.of K)) e =
      Stacks.SheafOfModules.pullbackPicardHom (projectiveSpaceOverMap m g)
        (Stacks.PicardUFD.projectiveTwistClassHom m (Spec (CommRingCat.of k)) e) :=
    (Stacks.PicardUFD.pullbackPicardHom_projectiveTwistClassHom m g e).symm
  rw [← h1, h2, ← Stacks.SheafOfModules.pullbackPicardHom_comp_apply,
    ← Stacks.SheafOfModules.pullbackPicardHom_comp_apply,
    Category.assoc, h,
    Stacks.SheafOfModules.pullbackPicardHom_comp_apply,
    Stacks.SheafOfModules.pullbackPicardHom_comp_apply]
  obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hPic
    (Stacks.SheafOfModules.pullbackPicardHom j
      (Stacks.SheafOfModules.pullbackPicardHom (pnIso k m).hom
        (Stacks.PicardUFD.projectiveTwistClassHom m (Spec (CommRingCat.of k)) e))))
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
  rw [← map_nsmul, h0, map_zero]

/-- The base change of an open immersion `j : U ⟶ P`, expressed through a cartesian
square `P' = P ×_S S'` and a cartesian square `A = U ×_S S'`, is an open immersion. -/
theorem isOpenImmersion_lift_of_isPullback {S' S P' P U A : Scheme.{u}} (g : S' ⟶ S) (st : P ⟶ S)
    (st' : P' ⟶ S') (fst' : P' ⟶ P) (hP : IsPullback fst' st' st g) (j : U ⟶ P)
    [IsOpenImmersion j] (a : A ⟶ U) (b : A ⟶ S') (hA : IsPullback a b (j ≫ st) g)
    (lift : A ⟶ P')
    (h1 : lift ≫ fst' = a ≫ j) (h2 : lift ≫ st' = b) :
    IsOpenImmersion lift := by
  have hsq : IsPullback lift a fst' j := by
    refine IsPullback.of_right ?_ h1 hP.flip
    rw [h2]
    exact hA.flip
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq.flip ‹_›

open Order in
/-- **Flat morphisms do not increase codimension**: `coheight (f x) ≤ coheight x`
(going-down: a strict generalization of `f x` lifts to a strict generalization of `x`). -/
theorem coheight_map_le_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (x : X) :
    coheight (f x) ≤ coheight x := by
  have lift : ∀ (x : X) (y : Y), f x < y → ∃ x', x < x' ∧ f x' = y := by
    intro x y hxy
    obtain ⟨x', hx'x, hfx'⟩ := Flat.generalizingMap f (Scheme.le_iff_specializes.mp hxy.le)
    have hne : x' ≠ x := fun heq => by
      subst heq
      exact (ne_of_gt hxy) hfx'.symm
    refine ⟨x', lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hx'x) fun hle => hne ?_, hfx'⟩
    exact (Specializes.antisymm hx'x (Scheme.le_iff_specializes.mp hle)).eq
  suffices h : ∀ (n : ℕ) (x : X), coheight x ≤ n → coheight (f x) ≤ n by
    by_cases hx : coheight x = ⊤
    · simp [hx]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hx
      rw [← hn]
      exact h n x hn.symm.le
  intro n
  induction n with
  | zero =>
    intro x hx
    have hxm : IsMax x := coheight_eq_zero.mp (le_antisymm (by simpa using hx) bot_le)
    have hmax : IsMax (f x) := fun y' hy => by
      by_contra hn
      obtain ⟨x', hx', -⟩ := lift x y' (lt_of_le_not_ge hy hn)
      exact hxm.not_lt hx'
    simpa using (coheight_eq_zero.mpr hmax).le
  | succ n ih =>
    intro x hx
    refine coheight_le_coe_iff.mpr fun y hy => ?_
    obtain ⟨x', hx', rfl⟩ := lift x y hy
    have h1 : coheight x' < ((n + 1 : ℕ) : ℕ∞) := coheight_le_coe_iff.mp hx x' hx'
    have h2 : coheight x' ≤ n := by
      push_cast at h1
      exact (ENat.lt_add_one_iff (ENat.natCast_ne_top n)).mp h1
    exact lt_of_le_of_lt (ih x' h2) (by exact_mod_cast Nat.lt_succ_self n)

open Order in
/-- A closed immersion `ι : Z ⟶ X` of integral schemes of finite type over `k` with
`dim X = dim Z + 1` (`dim Z` finite) sends the generic point of `Z` to a point of codimension one. -/
theorem coheight_closedImmersion_genericPoint {k : Type u} [Field k] {X Z : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} [IsIntegral X] [LocallyOfFiniteType f] (ι : Z ⟶ X)
    [IsClosedImmersion ι] [IsIntegral Z] {n : ℕ} (hn : topologicalKrullDim Z = n)
    (hdim : topologicalKrullDim X = topologicalKrullDim Z + 1) (z : Z) (hz : coheight z = 0) :
    coheight (ι z) = 1 := by
  have hd1 := KLOS.Bertini.CM.dim_closure_add_coheight (ι ≫ f) z
  have hd2 := KLOS.Bertini.CM.dim_closure_add_coheight f (ι z)
  have hd3 := KLOS.Ji.dim_closure_closedEmbedding ι.isClosedEmbedding z
  rw [hz] at hd1
  simp only [Nat.cast_zero, WithBot.coe_zero, add_zero] at hd1
  rw [hd3, hd1, hdim, hn] at hd2
  generalize coheight (ι z) = c at hd2 ⊢
  induction c using ENat.recTopCoe with
  | top =>
    exfalso
    have h : ((n : ℕ∞) + ⊤ : ℕ∞) = (n : ℕ∞) + 1 := by exact_mod_cast hd2
    simp at h
    exact absurd h.symm (by exact_mod_cast ENat.coe_ne_top (n + 1))
  | coe m =>
    have : ((n + m : ℕ) : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
      push_cast at hd2 ⊢
      exact_mod_cast hd2
    have h2 : n + m = n + 1 := by exact_mod_cast this
    have : m = 1 := by omega
    simp [this]

open Stacks.Divisors KLOS.Lsim in
/-- **A finitely supported divisor of the class of an invertible module avoiding a given point.**
On a Noetherian integral scheme `Y`, for an invertible module `M` and any point `p`, there is a
finitely supported divisor `D` with `HasDivClass M D` and `p ∉ D.supp`: take the divisor of the
meromorphic section whose generic value is the germ of a local generator of `M` at `p`. -/
theorem exists_hasDivClass_isFin_notMem_supp {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [CompactSpace Y] (M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] (p : Y) :
    ∃ D : KLOS.Div Y, KLOS.HasDivClass M D ∧ D.IsFin ∧ p ∉ D.supp := by
  obtain ⟨W, hpW, t, ht⟩ := isTrivializedNear_of_isInvertible M p
  have hηW : genericPoint Y ∈ W := genericPoint_mem_of_mem hpW
  set σ : M.presheaf.stalk (genericPoint Y) := M.presheaf.germ W (genericPoint Y) hηW t with hσdef
  have hσ : σ ≠ 0 := by
    intro h0
    have hb := (ht (genericPoint Y) hηW).1
    have : (1 : Y.presheaf.stalk (genericPoint Y)) = 0 := by
      apply hb
      simp only [hσdef] at h0
      simp only [h0, smul_zero]
    exact one_ne_zero this
  have hcls := KLOS.ODB.hasDivClass_ordAt M hσ
  refine ⟨_, hcls, ?_, ?_⟩
  · obtain ⟨Wd, hWd, -⟩ := hcls
    haveI : IsNoetherian Y := { }
    have hfin := (mem_weilDivisor_iff_finite_support _).1 Wd.2
    have : Function.support (fun y : KLOS.CodimOne Y => ordAt M σ y.1) =
        (codimOneEquivPrimeDivisor Y) ⁻¹' (Function.support Wd.1) := by
      ext y
      simp only [Function.mem_support, Set.mem_preimage, ← hWd y]
    rw [KLOS.Div.IsFin, this]
    exact hfin.preimage (codimOneEquivPrimeDivisor Y).injective.injOn
  · intro hp
    simp only [KLOS.Div.supp, Set.mem_iUnion] at hp
    obtain ⟨y, hy, hpy⟩ := hp
    have hyp : y.1 ⤳ p := specializes_iff_mem_closure.2 hpy
    have hyW : y.1 ∈ W := hyp.mem_open W.isOpen hpW
    apply hy
    have hcoord : IsCoordinateAt M y.1 σ (1 : Y.functionField) :=
      ⟨M.presheaf.germ W y.1 hyW t, ht y.1 hyW, by
        rw [one_smul, toGenericStalk_germ hyW hηW]⟩
    show ordAt M σ y.1 = 0
    rw [ordAt_eq hcoord]
    simp

end KLOS.Ji.BC

end
