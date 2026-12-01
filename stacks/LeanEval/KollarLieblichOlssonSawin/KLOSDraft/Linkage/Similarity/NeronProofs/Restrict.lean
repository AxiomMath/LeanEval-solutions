module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.VReg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.Core
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.RestrictAux

set_option maxSynthPendingDepth 3

/-!
# Restricting an effective divisor of `X` to a curve `C ⊂ V` (book 8.4.7 / 8.5.11)

For `D = Σ_b D_b [b]` an effective finite divisor on a normal `X` and a closed integral
`C ⊂ V` (regular locus) not contained in any `b`, the line bundle `𝒪_V(D|_V)` on `V` (the unique `y`
with `c₁(y) = [D|_V]`) pulls back to a line bundle on `C` with `c₁ = Σ_Z (Σ_b D_b i_Z(b, C)) [Z]`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  (V : X.Opens) (hV : (V : Set X) = {x | IsRegularLocalRing (X.presheaf.stalk x)})
  {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [CompactSpace C]
  (ι : C ⟶ X) [IsClosedImmersion ι] (hCV : Set.range ι ⊆ V)

include hV in
/-- The codimension-one points of `X` are the prime divisors of the regular locus `V`. -/
def codimOneEquivV : CodimOne X ≃ PrimeDivisor V.toScheme :=
  (codimOneEquivPrimeDivisor X).trans (primeDivisorRestrictEquiv V (two_le_codim V hV))

@[simp]
theorem ι_genericPoint_codimOneEquivV (b : CodimOne X) :
    V.ι (codimOneEquivV V hV b).genericPoint = b.1 := by
  simp [codimOneEquivV]

theorem primeDivisorRestrictEquiv_symm_codimOneEquivV (b : CodimOne X) :
    (primeDivisorRestrictEquiv V (two_le_codim V hV)).symm (codimOneEquivV V hV b) =
      codimOneEquivPrimeDivisor X b := by
  simp [codimOneEquivV]

include hV hCV in
theorem restrict_to_curve (D : Div X) (hD : Function.support D |>.Finite) (hD0 : 0 ≤ D)
    (hCD : ∀ b : CodimOne X, D b ≠ 0 → ¬ Set.range ι ⊆ closure {b.1}) :
    ∃ y : V.toScheme.picardGroup,
      haveI := isIntegral_V V hV
      haveI := isDominant_V V hV
      picardToWeilDivisorClassGroup V.toScheme y =
        weilDivisorClassRestrictEquiv V (two_le_codim V hV) (divWeil D hD : weilDivisorClassGroup X) ∧
      ∃ W : WeilDivisor C, (∀ Z : PrimeDivisor C,
          W.val Z = ∑ b ∈ hD.toFinset, D b * ((KLOS.intersMult ι Z.genericPoint b.1).toNat : ℤ)) ∧
        picardToWeilDivisorClassGroup C (Stacks.SheafOfModules.pullbackPicardHom
          (IsOpenImmersion.lift V.ι ι (by rw [Scheme.Opens.range_ι]; exact hCV)) y) =
          (W : weilDivisorClassGroup C) := by
  haveI := isIntegral_V V hV
  haveI := isDominant_V V hV
  set g := IsOpenImmersion.lift V.ι ι (by rw [Scheme.Opens.range_ι]; exact hCV) with hg
  have hfac : g ≫ V.ι = ι := IsOpenImmersion.lift_fac _ _ _
  haveI : IsClosedImmersion (g ≫ V.ι) := by rw [hfac]; infer_instance
  haveI : IsClosedImmersion g := IsClosedImmersion.of_comp g V.ι
  set e := codimOneEquivV V hV with he_def
  have he : ∀ b, V.ι (e b).genericPoint = b.1 := ι_genericPoint_codimOneEquivV V hV
  have hS : ∀ p ∈ hD.toFinset.map e.toEmbedding,
      g (genericPoint C) ∉ closure {p.genericPoint} := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hp
    refine genericPoint_not_mem_closure_of_comp V.ι g ι hfac _ ?_
    rw [Equiv.coe_toEmbedding, he]
    exact hCD b ((Set.Finite.mem_toFinset hD).mp hb)
  obtain ⟨y, hy, W, hW, hpull⟩ := core_pullback (ufd_stalk V hV) g
    (hD.toFinset.map e.toEmbedding) (fun p => (D (e.symm p)).toNat) hS
  refine ⟨y, ?_, W, ?_, hpull⟩
  · rw [hy, weilDivisorClassRestrictEquiv_mk]
    congr 1
    refine Subtype.ext (funext fun p => ?_)
    obtain ⟨q, rfl⟩ := e.surjective p
    rw [weilDivisorRestrictEquiv_apply_val, he_def, primeDivisorRestrictEquiv_symm_codimOneEquivV,
      divWeil_apply, AddSubgroup.val_finset_sum, Finset.sum_apply, Finset.sum_map]
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, AddSubgroup.coe_zsmul, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single q]
    · rw [PrimeDivisor.toWeilDivisor_val_self, mul_one, Int.toNat_of_nonneg (hD0 q)]
    · intro b _ hbq
      rw [PrimeDivisor.toWeilDivisor_val_of_ne (fun h => hbq (e.injective h).symm), mul_zero]
    · intro hq
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hq
      simp [hq]
  · intro Z
    rw [hW Z, Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hI := intersMult_comp_openImmersion V.ι g Z.genericPoint (e b).genericPoint
    rw [hfac, he] at hI
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, hI, Int.toNat_of_nonneg (hD0 b)]

include hV hCV in
/-- Positivity of the local intersection multiplicity at a codimension-one point of `C` lying on `b`
(and finiteness: `toNat` is the genuine length). -/
theorem intersMult_pos_X (b : CodimOne X) (hb : ¬ Set.range ι ⊆ closure {b.1})
    (c : CodimOne C) (h : b.1 ⤳ ι c.1) :
    KLOS.intersMult ι c.1 b.1 ≠ ⊤ ∧ 1 ≤ (KLOS.intersMult ι c.1 b.1).toNat := by
  haveI := isIntegral_V V hV
  set g := IsOpenImmersion.lift V.ι ι (by rw [Scheme.Opens.range_ι]; exact hCV) with hg
  have hfac : g ≫ V.ι = ι := IsOpenImmersion.lift_fac _ _ _
  haveI : IsClosedImmersion (g ≫ V.ι) := by rw [hfac]; infer_instance
  haveI : IsClosedImmersion g := IsClosedImmersion.of_comp g V.ι
  set bY := codimOneEquivV V hV b
  have he : V.ι bY.genericPoint = b.1 := ι_genericPoint_codimOneEquivV V hV b
  have hI := intersMult_comp_openImmersion V.ι g c.1 bY.genericPoint
  rw [hfac, he] at hI
  rw [hI]
  refine intersMult_pos_Y (ufd_stalk V hV) g bY ?_ c.1 c.2 ?_
  · exact genericPoint_not_mem_closure_of_comp V.ι g ι hfac _ (by rwa [he])
  · refine V.ι.isOpenEmbedding.isInducing.specializes_iff.mp ?_
    rw [he]
    have h2 : V.ι (g c.1) = ι c.1 := by rw [← hfac]; rfl
    rwa [h2]

/-- `intersMult` is `0` when `c` does not lie on `b`. -/
theorem intersMult_eq_zero_of_not_specializes (c : C) (b : X) (h : ¬ b ⤳ ι c) :
    KLOS.intersMult ι c b = 0 := by
  simp [KLOS.intersMult, h]

end KLOS.Lsim

end
