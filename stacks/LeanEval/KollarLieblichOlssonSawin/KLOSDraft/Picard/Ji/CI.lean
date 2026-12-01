module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIComp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Bertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.Algebra

set_option maxSynthPendingDepth 3

/-!
# Complete intersections: the pieces of `Lsim.ci_generic_good` that do not depend on Ji's Bertini lemma

`ci_generic_good` (DetectProofs/Ci.lean) is proved by induction on the number `c` of sections
(`Z₀ = X`, `Z_{j+1} = Z_j ∩ Z(s_{j+1})`), applying `lefschetz_cl_hypersurface` (dense form, with the
system `V ⊇ Veronese`, see `Ji/BertiniDecomp/Veronese.lean`) to the normal projective variety `Z_j`.
Two ingredients are independent of that Bertini machinery:

* (ii) `lefschetzGoodAux_comp`: `LefschetzGoodAux` composes (the dimension clause was dropped from
  `LefschetzGoodAux`, since `dim X = dim Z + 1` is false for complete intersections of codimension `≥ 2`);
* (iii) `generic_inter_irreducible`: the clauses `closure {x} ∩ Z_j` irreducible of the right
  dimension are preserved by a general section (`bertini_irreducible_of_ample` on the integral closed
  subscheme `closure {x} ∩ Z_j`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji

section Comp

variable {X Z₁ Z₂ : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Z₁]
  [IsLocallyNoetherian Z₁] [IsIntegral Z₂] [IsLocallyNoetherian Z₂]

/-- **(ii) Transitivity of Lefschetz-goodness.**  `Z₂ ⊆ Z₁ ⊆ X`, both steps `LefschetzGoodAux`, and `X`
regular at the images of the codimension-one points of `Z₂` (so that `D` is Cartier there).
Proof: for `D` finite on `X` with `ξ_{Z₂} ∉ D.supp` also `ξ_{Z₁} ∉ D.supp` (`Z₂ ⊆ Z₁`); `D₁ := D|_{Z₁}`
is finite with `ξ_{Z₂} ∉ D₁.supp`, `restrictDiv (ι₂ ≫ ι₁) D = restrictDiv ι₂ D₁` (local equations
compose; `D` is Cartier at `ξ_{Z₂}` since `X` is regular at the image of any codimension-one point of
`Z₂` and regularity generalises); if `D|_{Z₂}` is principal, `Z₂`-goodness gives `m D₁` principal and
`Z₁`-goodness gives `m' (m D)` principal. -/
theorem lefschetzGoodAux_comp [IsNormal X] [CompactSpace Z₁] (ι₁ : Z₁ ⟶ X) (ι₂ : Z₂ ⟶ Z₁)
    [IsClosedImmersion ι₁] [IsClosedImmersion ι₂] (h₁ : LefschetzGoodAux ι₁)
    (h₂ : LefschetzGoodAux ι₂)
    (hreg : ∀ w : CodimOne Z₂, IsRegularLocalRing (X.presheaf.stalk (ι₁ (ι₂ w.1)))) :
    LefschetzGoodAux (ι₂ ≫ ι₁) :=
  Comp.lefschetzGoodAux_comp_aux ι₁ ι₂ hreg h₁ h₂

end Comp

section Clauses

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- **(iii) A general section keeps `T ∩ Z(s)` irreducible of dimension `dim T - 1`.**  `T ⊆ X` closed
irreducible of dimension `≥ 2`, `L` ample, `V` base-point-free: for `s` in a generic subset of `V`,
`T ∩ Z(s)` is nonempty, irreducible and of dimension `dim T - 1`.  (Apply `bertini_irreducible_of_ample`
to the integral closed subscheme `T` with the restricted system; dimension via
`topologicalKrullDim_inter_le` and `dim_inter_zeroLocus_ge`; nonempty since `L` is ample and
`dim T ≥ 1`.) -/
theorem generic_inter_irreducible [CharZero k] [IsIntegral X] [IsProper f] [Infinite k]
    (hX : NPVar X k f) (T : Set X) (hTc : IsClosed T) (hTi : IsIrreducible T)
    (hT : (2 : WithBot ℕ∞) ≤ topologicalKrullDim T)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (V : Submodule k (Stacks.Bertini.globalSections k f L))
    (hV : Bertini.IsBaseFree (L := L) V) :
    IsGenericSet (k := k) {s : V | (T ∩ zeroSetOf L (s.1 : Γ(L, ⊤))).Nonempty ∧
      IsIrreducible (T ∩ zeroSetOf L (s.1 : Γ(L, ⊤))) ∧
      topologicalKrullDim ↥(T ∩ zeroSetOf L (s.1 : Γ(L, ⊤))) + 1 = topologicalKrullDim T} := by
  haveI := hX.isIntegral
  haveI := hX.isProper
  haveI := hX.charZero
  haveI := hX.isLocallyNoetherian
  haveI : Stacks.Ample.IsInvertibleModule X L := inferInstance
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f L) :=
    Serre.finiteDimensional_globalSections_invertible f _
  haveI : FiniteDimensional k V := inferInstance
  obtain ⟨n, hn⟩ := hX.exists_dim
  have hTle : topologicalKrullDim T ≤ (n : WithBot ℕ∞) :=
    (topologicalKrullDim_subspace_le X T).trans hn.le
  obtain ⟨d, hd⟩ : ∃ d : ℕ, topologicalKrullDim T = (d : WithBot ℕ∞) := by
    generalize topologicalKrullDim T = e at hT hTle
    induction e using WithBot.recBotCoe with
    | bot => exact absurd hT (by simp)
    | coe e =>
      induction e using ENat.recTopCoe with
      | top => exact absurd (WithBot.coe_le_coe.1 hTle) (by simp)
      | coe m => exact ⟨m, rfl⟩
  have hd2 : 2 ≤ d := by
    rw [hd] at hT; exact_mod_cast hT
  have hirr := Link.Lift.isGeneral_inter_irreducible hX hL V hV T ⟨hTc, hTi, hT⟩
  obtain ⟨x, hxT⟩ : ∃ x : X, x ∈ T ∧ T ⊆ closure {x} := by
    have hg := IsIrreducible.isGenericPoint_genericPoint_closure hTi
    refine ⟨IsIrreducible.genericPoint hTi, ?_, ?_⟩
    · have := hg.mem
      rwa [hTc.closure_eq] at this
    · have := hg.def
      rw [hTc.closure_eq] at this
      exact this.ge
  have hnot := Link.Lift.isGeneral_notMem_locus V hV x
  let D : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨T, hTc⟩
  have hDs : (D.support : Set X) = T := by
    simp [D, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  refine KLOS.Lefschetz.IsGenericSet.mono (KLOS.Lefschetz.isGenericSet_of_isGeneral (hirr.and hnot)) ?_
  rintro s ⟨hs, hxs⟩
  have hZ : IsClosed (Bertini.locus s) := (Stacks.Chow.zeroSchemeOfSection X L (Bertini.sec s)).support.isClosed
  have heq : zeroSetOf L (s.1 : Γ(L, ⊤)) = Bertini.locus s :=
    (Gen.zeroLocus_eq_zeroSetOf' L (Bertini.sec s)).symm
  rw [Set.mem_setOf_eq, heq]
  refine ⟨hs.nonempty, hs, ?_⟩
  have hne : ¬ T ⊆ Bertini.locus s := fun h => hxs (h hxT.1)
  have hle := Bertini.Tuple.topologicalKrullDim_inter_le hTc hTi hZ hne (by omega) hd
  have hge := Bertini.Tuple.Proved.dim_inter_zeroLocus_ge f hL D (by rw [hDs]; exact hTi) d
    (by omega) (by rw [hDs]; exact hd) (Bertini.sec s)
  rw [hDs] at hge
  have hEq : topologicalKrullDim ↥(T ∩ Bertini.locus s) = ((d - 1 : ℕ) : WithBot ℕ∞) :=
    le_antisymm hle hge
  rw [hEq, hd]
  have : (d - 1) + 1 = d := by omega
  exact_mod_cast this

end Clauses

end KLOS.Ji

end
