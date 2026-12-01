module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelCart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.VeryAmple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Calculus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Principle
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.ZeroDiv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.VanishingImage
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.Algebra
public import StacksFrontier.AlgebraicGeometry.AmplePowers.Basic

set_option maxSynthPendingDepth 3

/-!
# Kernel, (c4a): Bertini part (helpers)

* `isAmple_tpow_of_veryAmple'`: `L₀` very ample, `d ≥ 1` give `L₀^d` ample.
* `exists_finDiv_missing`: for a section `t` not vanishing at `ζ`, the divisor of `t` is a finitely
  supported divisor of the class of `M` missing `ζ`.
* `bertiniNC_generic_aux`: the statement of `exists_bertiniGoodNC_generic` (c4a).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji

section Divisor

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- A section `t` of an invertible module `M` that does not vanish at `ζ` gives a finitely supported
divisor of the class of `M` whose support misses `ζ`. -/
theorem exists_finDiv_missing [IsNormal X] [CompactSpace X] (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (t : Γ(M, ⊤)) (ζ : X) (hζ : ζ ∉ KLOS.Bertini.zeroLocus M t) :
    ∃ H : Div X, HasDivClass M H ∧ H.IsFin ∧ ζ ∉ H.supp := by
  rw [KLOS.Gen.zeroLocus_eq_zeroSetOf'] at hζ
  have ht : KLOS.Lsim.genVal M t ≠ 0 := KLOS.Lsim.genVal_ne_zero_of_notMem_zeroSetOf hζ
  refine ⟨fun y => KLOS.Lsim.ordAt M (KLOS.Lsim.genVal M t) y.1,
    KLOS.ODB.hasDivClass_ordAt M ht, ?_, ?_⟩
  · refine (KLOS.Lsim.finite_codimOne_mem_zeroSetOf ht).subset fun y hy => ?_
    exact (KLOS.Lsim.ordAt_pos_iff_mem_zeroSetOf ht y).1
      (lt_of_le_of_ne (KLOS.Lsim.ordAt_genVal_nonneg t y.1) (Ne.symm hy))
  · rw [← KLOS.ODB.zeroSetOf_eq_supp ht (fun y => rfl)]
    exact hζ

end Divisor

section Main

variable {X : Scheme.{u}} {k : Type u} [Field k]
variable [IsIntegral X] [IsLocallyNoetherian X] {f : X ⟶ Spec (.of k)}
  (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀] {d : ℕ}
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]

/-- `L₀` very ample and `d ≥ 1` give `L₀^d` ample. -/
theorem isAmple_tpow_of_veryAmple' (hL₀ : IsVeryAmpleModule f L₀) (hd : 1 ≤ d) :
    Scheme.Modules.IsAmple X (tensorPowModule X L₀ (d : ℤ)) :=
  (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).2
    (Stacks.AmplePowers.isAmple_tensorPowModule_of_isAmple L₀ d hd
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L₀).1
        (isAmple_of_isVeryAmpleModule hL₀)))

variable (V : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))))

/-- (c4a), unfolded form of `BertiniGoodNC`. -/
theorem bertiniNC_generic_aux [Infinite k] [IsProper f] (hX : NPVar X k f)
    (hdim : 3 ≤ topologicalKrullDim X) (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d)
    (hV : ContainsVeronese f L₀ d V) :
    ∃ B : Set V, IsGenericSet (k := k) B ∧ ∀ s ∈ B,
      let Z := (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
        ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)))
      ∃ (_ : IsIntegral Z.subscheme) (_ : IsLocallyNoetherian Z.subscheme),
        IsNormalScheme Z.subscheme ∧ topologicalKrullDim X = topologicalKrullDim Z.subscheme + 1 ∧
        1 ≤ topologicalKrullDim Z.subscheme ∧ IsProper (Z.subschemeι ≫ f) ∧
        ∃ H : Div X, HasDivClass (tensorPowModule X L₀ (d : ℤ)) H ∧ H.IsFin ∧
          Z.subschemeι (genericPoint Z.subscheme) ∉ H.supp := by
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) := by
    haveI : (tensorPowModule X L₀ (d : ℤ)).IsCoherent :=
      Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible _ _
    haveI : IsNoetherian X := {}
    have := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := k) (f := f)
      (tensorPowModule X L₀ (d : ℤ))
    exact LinearEquiv.finiteDimensional
      (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f _).symm
  haveI : FiniteDimensional k V := inferInstance
  let M := tensorPowModule X L₀ (d : ℤ)
  have hamp : Scheme.Modules.IsAmple X M := isAmple_tpow_of_veryAmple' L₀ hL₀ (by omega)
  have hW : ∀ x : X, IsGenericSet (k := k) (((vanAt f M x).comap V.subtype : Set V)ᶜ) :=
    fun x => by
    exact isGenericSet_compl_of_ne_top _ (hV.vanAt_comap_ne_top (show 1 ≤ d by omega) x)
  have hbpf : IsBasepointFree f M V := hV.isBasepointFree (show 1 ≤ d by omega)
  have hB1 := KLOS.Lefschetz.npvar_zeroScheme_generic hX
    ((by norm_num : (2 : WithBot ℕ∞) ≤ 3).trans hdim) M hamp V hbpf
  refine ⟨_, KLOS.Lefschetz.IsGenericSet.inter hB1 (hW (genericPoint X)), ?_⟩
  rintro s ⟨hs1, hs2⟩
  intro Z
  have hZ : NPVar Z.subscheme k (Z.subschemeι ≫ f) := hs1
  haveI := hZ.irreducible
  have hsne : ((s : V).1 : Γ(M, ⊤)) ≠ 0 := fun h0 => by
    apply hs2
    have : (s : V).1 = 0 := h0
    show (s : V).1 ∈ vanAt f M (genericPoint X)
    rw [this]; exact Submodule.zero_mem _
  obtain ⟨m, hm⟩ := AlgebraicGeometry.exists_topologicalKrullDim_eq_natCast_of_isProper k f
    ⟨genericPoint X⟩
  have hm3 : 3 ≤ m := by
    have := hdim
    rw [hm] at this
    exact_mod_cast this
  obtain ⟨e, rfl⟩ : ∃ e, m = e + 1 := ⟨m - 1, by omega⟩
  have hZdim : topologicalKrullDim Z.subscheme = (e : WithBot ℕ∞) :=
    Stacks.Chow.topologicalKrullDim_zeroScheme_eq_of_ne_zero (f := f) M _ hsne hm
  refine ⟨hZ.isIntegral, hZ.isLocallyNoetherian, hZ.normal, ?_, ?_, hZ.isProper, ?_⟩
  · rw [hm, hZdim]; norm_cast
  · rw [hZdim]; exact_mod_cast (by omega : 1 ≤ e)
  · set ζ := Z.subschemeι (genericPoint Z.subscheme)
    obtain ⟨t, ht⟩ : ∃ t, t ∉ vanAt f M ζ := by
      by_contra h
      push Not at h
      exact vanAt_ne_top (f := f) L₀ hL₀ (show 1 ≤ d by omega) ζ (eq_top_iff.2 fun t _ => h t)
    haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
    exact exists_finDiv_missing M _ ζ (notMem_zeroLocus_of_notMem_vanAt f M ζ t ht)

end Main

end KLOS.Ji

end
