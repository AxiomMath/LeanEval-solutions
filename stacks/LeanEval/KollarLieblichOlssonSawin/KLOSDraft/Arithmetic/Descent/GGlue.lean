module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceEval
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Num
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GSetting
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.Final
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueNumAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueAbstract
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GTraceBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueTorsion

set_option maxSynthPendingDepth 3

/-!
# Glue: from `Num(T̃)` finitely generated to `hfg` (Shioda–Tate), see `blueprint/B-LNT-glue.md`

Final assembly; the nodes below were originally stubs and are now all proved in the imported files.  Nodes:
* `exists_kModel` (G0): the base change of `GSetting k Cb U T cb j π` to an algebraically closed `K ⊇ k`,
  with a regular projective model.
* `relJacobianK_surjective` (G1): `Pic⁰(T_K) → 𝒥(U_K)` is onto (`Br(U_K) = 0`).
* `exists_numMap` (G2): the Shioda–Tate map `Ψ : Pic(T_K) → Q`, `Q` finitely generated, kernel
  `Pic^τ` up to bounded torsion.
* `picTau_mem_trace` (G3): `m · Pic^τ(T̃)|_{T_K}` is in the image of a constant abelian variety
  (Picard variety of `T̃`).
* `secEquiv` (G6a): `𝒥(K ⊗ A) = 𝒥̄(Ā)`.
* `torsion_sections_finite` (G5): `𝒥̄(Ā)[n]` is finite.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron Stacks.SheafOfModules
open KLOS.Neron.Spec (PtsAt VanishesAt Sections picDegZero EssFT)

open KLOS.Descent.Lnt (GSetting)
open KLOS.Neron.Spec.G (IsGBase Chart)
open KLOS.Descent.Glue

universe u

namespace KLOS.Descent.G.Glue

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- A model of the base change `T_K` of the family: a `K`-`Setting` `(U', T')` identified with the
base change of `(U, T)`, together with a regular projective model `S ⊇ T'` over `ℙ¹_K`. -/
structure KModel (h : GSetting k Cb U T cb j π) (K : Type u) [Field K] [Algebra k K] where
  Cb' : Scheme.{u}
  cb' : Cb' ⟶ Spec (.of K)
  U' : Scheme.{u}
  T' : Scheme.{u}
  j' : U' ⟶ Cb'
  π' : T' ⟶ U'
  setting : Lnt.GSetting K Cb' U' T' cb' j' π'
  eT : baseChangeK (j ≫ cb) π K ≅ T'
  S : Scheme.{u}
  fS : S ⟶ Spec (.of K)
  p : S ⟶ Cb'
  ι : T' ⟶ S
  isIntegral : IsIntegral S
  isRegular : AlgebraicGeometry.IsRegular S
  isProper : IsProper fS
  projective : KLOS.LeanEvalDefs.IsProjectiveHom fS
  flat : Flat p
  bijective : ∀ V : Cb'.Opens, Function.Bijective (p.app V).hom
  dim : topologicalKrullDim S = 2
  comp : p ≫ cb' = fS
  /-- coherence of the identification `eT` with the structure maps to `Spec K` -/
  coh : eT.hom ≫ ι ≫ fS = pullback.snd (π ≫ j ≫ cb) (specExt k K)
  isOpenImmersion : IsOpenImmersion ι
  isPullback : IsPullback ι π' p j'

attribute [instance] KModel.isProper KModel.isIntegral KModel.isOpenImmersion

variable {h : GSetting k Cb U T cb j π} {K : Type u} [Field K] [Algebra k K]

/-- `Pic^τ(T_K)`: the restrictions to `T_K` of numerically trivial classes of the regular model. -/
def PicTau (M : KModel h K) : AddSubgroup (baseChangeK (j ≫ cb) π K).picardGroup :=
  (Lnt.numTrivSubgroup M.fS M.dim).map
    ((pullbackPicardHom M.eT.hom).comp (pullbackPicardHom M.ι))

theorem picTau_eq (M : KModel h K) :
    PicTau M = ((Lnt.numTrivSubgroup M.fS M.dim).map
      (pullbackPicardHom M.ι : M.S.picardGroup →+ M.T'.picardGroup)).map
      (picardGroupAddEquivOfIso M.eT).symm.toAddMonoidHom := by
  unfold PicTau
  rw [AddSubgroup.map_map]
  rfl

/-- `𝒥̄(Ū) ≃ 𝒥(K ⊗ A₀)` (`sectionsPullback`, with the `Jbar` instances). -/
def secEquiv (Ab : Type u) [CommRing Ab] [Algebra k Ab] (K : Type u) [Field K] [Algebra k K]
    (J : Over (Spec (CommRingCat.of (Ab)))) [GrpObj J] :
    Sections (Jbar (k := k) K J) ≃* Sec (k := k) Ab J K :=
  sectionsPullback (inclA (k := k) Ab K) J

section Nodes

variable {Ab : Type u} [CommRing Ab] [Algebra k Ab] (J : Over (Spec (CommRingCat.of Ab))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]

/-- **G2c.** `Pic(S) → Pic(T')` is onto with finitely generated (vertical) kernel for the regular
model `S ⊇ T'` (Pic = Cl for regular `S, T'`; `restrictClass` of `Vertical`; the missing piece is the
compatibility of `c₁` with restriction to the open `T'`, i.e. of Stacks' `modulePullback` with
`Scheme.Modules.restrict`; est. 300–600 lines). -/
theorem pullbackPicardHom_surjective_fgker (M : KModel h K) [IsAlgClosed K] [CharZero K] :
    Function.Surjective (pullbackPicardHom M.ι : M.S.picardGroup →+ M.T'.picardGroup) ∧
      (pullbackPicardHom M.ι : M.S.picardGroup →+ M.T'.picardGroup).ker.FG := by
  haveI := M.isIntegral
  haveI : IsNoetherian M.S :=
    Lnt.Vertical.isNoetherian_of_regular_projective M.projective M.isRegular
  haveI : Nonempty M.T' := M.setting.isIntegral_T.nonempty
  haveI := M.isOpenImmersion
  exact pic_restrict_surj_fgker M.ι M.isRegular

/-- `Num(S)` is finitely generated for the given regular model (Route F). -/
theorem num_fg (M : KModel h K) [IsAlgClosed K] [CharZero K] :
    AddGroup.FG (Lnt.NumGroup M.fS M.dim) := by
  have hM : Lnt.IsRegularModel M.cb' M.j' M.π' M.fS M.p M.ι :=
    ⟨M.isIntegral, M.isRegular, M.projective, M.comp, M.isOpenImmersion, M.isPullback, M.flat,
      M.bijective⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Lnt.addGroup_fg_numGroup M.fS M.dim 2 Nat.prime_two
    (Lnt.finite_pic_quot_model M.setting hM 2 (Lnt.F3.finite_pic_quot_total' M.setting 2))

/-- **G2 (Shioda–Tate map), without the Jacobian datum.** -/
theorem exists_numMap' [IsAlgClosed K] [CharZero K] (M : KModel h K) :
    ∃ (Q : Type (u + 1)) (_ : AddCommGroup Q) (_ : AddGroup.FG Q) (_ : NoZeroSMulDivisors ℤ Q)
      (Ψ : (baseChangeK (j ≫ cb) π K).picardGroup →+ Q) (e : ℕ),
      0 < e ∧ PicTau M ≤ Ψ.ker ∧ (∀ x, Ψ x = 0 → e • x ∈ PicTau M) := by
  obtain ⟨hsurj, hker⟩ := pullbackPicardHom_surjective_fgker M
  obtain ⟨Q, _, hQ, hQt, Ψ, e, he, h1, h2⟩ := exists_numMap_abstract
    (pullbackPicardHom M.ι : M.S.picardGroup →+ M.T'.picardGroup) hsurj hker
    (Lnt.numTrivSubgroup M.fS M.dim) (num_fg M)
  rw [picTau_eq]
  let eqv := picardGroupAddEquivOfIso M.eT
  refine ⟨Q, inferInstance, hQ, hQt, Ψ.comp eqv.toAddMonoidHom, e, he, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [AddMonoidHom.mem_ker]
    have := h1 hw
    rw [AddMonoidHom.mem_ker] at this
    show Ψ (eqv (eqv.symm w)) = 0
    rw [eqv.apply_symm_apply]
    exact this
  · intro x hx
    have hx' : Ψ (eqv x) = 0 := hx
    refine ⟨e • eqv x, h2 _ hx', ?_⟩
    show eqv.symm (e • eqv x) = e • x
    rw [map_nsmul, eqv.symm_apply_apply]

/-- **G5.** Only finitely many sections `g` of `𝒥̄` have `g^n = 1` (as `Ω`-points). -/
theorem torsion_sections_finite [IsAlgClosed K] [CharZero K]
    (n : ℕ) (hn : 0 < n)
    [IsDomain (K ⊗[k] Ab)] [Algebra.Smooth K (K ⊗[k] Ab)] :
    {g : Sections (Jbar (k := k) K J) |
      PtsAt.ofSection _ (baseChangeHom (k := K) (A := K ⊗[k] Ab) K) g ^ n = 1
      }.Finite := by
  haveI : IsAbelianScheme (Jbar (k := k) K J) := isAbelianScheme_pullback _ J
  haveI : IsCommMonObj (Jbar (k := k) K J) := pullback_isCommMonObj _ J
  exact torsion_sections_finite_ofSection (k := K) (Jbar (k := k) K J) n hn

end Nodes

end KLOS.Descent.G.Glue

end
