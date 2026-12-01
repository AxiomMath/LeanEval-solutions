module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.Defs
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.MatrixGroups.PSL2

/-! # `qs_two_dim_dickson`, step 1: the image of a quasisimple `T ≤ SL_2(F)` in `PSL_2(F)`

Part of the proof of the Dickson classification `qs_two_dim_dickson` (node 11 of
`BLUEPRINT-AbsIrr.md`, case B5 with `m = 2`; file chain `QS2DImage → QS2DList → QS2DSubfield →
QS2DA5 → QuasisimpleTwoDim`).

For a subgroup `T ≤ SL_2(F)` we define its image `qsImage T` in `PSL_2(F) = SL_2(F)/Z`, the natural
map `qsHom T : T →* PSL_2(F)`, and the subgroup `sl2Sub K ≤ SL_2(F)` for a subfield `K`.

## Main results

* `qsHom_ker` : for absolutely irreducible `T` the kernel of `T → PSL_2(F)` is the center of `T`.
* `qsImage_simple` : the image of a quasisimple absolutely irreducible `T ≤ SL_2(F)` is a
  nonabelian simple subgroup of `PSL_2(F)`.

## References

* Dickson, *Linear groups* (1901); Huppert, *Endliche Gruppen I*, II.8.27.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix RandomGeneration RandomGeneration.ClassS RandomGeneration.AschLinS
open CFSG.BenderSuzuki.MatrixGroups
open scoped commutatorElement

variable {F : Type} [Field F]

/-- The subgroup `SL_2(K) ≤ SL_2(F)` for a subfield `K`. -/
noncomputable def sl2Sub (K : Subfield F) : Subgroup (SpecialLinearGroup (Fin 2) F) :=
  (⊤ : Subgroup (SpecialLinearGroup (Fin 2) K)).map (SpecialLinearGroup.map K.subtype)

/-- The image of `T ≤ SL_2(F)` in `PSL_2(F) = SL_2(F) / Z`. -/
noncomputable def qsImage (T : Subgroup (SpecialLinearGroup (Fin 2) F)) :
    Subgroup (PSL2MatrixGroup F) :=
  T.map (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) F)))

/-- The natural map `T → PSL_2(F)`. -/
noncomputable def qsHom (T : Subgroup (SpecialLinearGroup (Fin 2) F)) :
    T →* PSL2MatrixGroup F :=
  (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) F))).comp T.subtype

/-- The range of `qsHom T` is `qsImage T`. -/
lemma qsHom_range (T : Subgroup (SpecialLinearGroup (Fin 2) F)) :
    (qsHom T).range = qsImage T := by
  unfold qsHom qsImage
  rw [MonoidHom.range_comp, Subgroup.range_subtype]

/-- For absolutely irreducible `T`, the kernel of `T → PSL_2(F)` is the center of `T`. -/
lemma qsHom_ker (T : Subgroup (SpecialLinearGroup (Fin 2) F)) (hT : AbsIrrSL T) :
    (qsHom T).ker = Subgroup.center T := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  have h1 : qsHom T x = 1 ↔ (x : SpecialLinearGroup (Fin 2) F) ∈
      Subgroup.center (SpecialLinearGroup (Fin 2) F) := by
    unfold qsHom
    simp [QuotientGroup.eq_one_iff]
  rw [h1, Subgroup.mem_center_iff]
  constructor
  · intro h z
    apply Subtype.ext
    exact h z.1
  · intro h g
    have hc : ∀ M ∈ Submodule.span F (((↑) : SpecialLinearGroup (Fin 2) F →
        Matrix (Fin 2) (Fin 2) F) '' (T : Set (SpecialLinearGroup (Fin 2) F))),
        M * (x : Matrix (Fin 2) (Fin 2) F) = (x : Matrix (Fin 2) (Fin 2) F) * M := by
      intro M hM
      induction hM using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨t, ht, rfl⟩ := hy
        have := congrArg (fun w : T => ((w : SpecialLinearGroup (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F)) (h ⟨t, ht⟩)
        simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at this
        exact this
      | zero => simp
      | add a b _ _ ha hb => simp [add_mul, mul_add, ha, hb]
      | smul c a _ ha => simp [Matrix.smul_mul, Matrix.mul_smul, ha]
    have hg := hc (g : Matrix (Fin 2) (Fin 2) F) (by rw [hT]; trivial)
    exact Subtype.ext hg

/-- The image in `PSL_2(F)` of a quasisimple absolutely irreducible `T ≤ SL_2(F)` is a
nonabelian simple group (`Z(T) = T ∩ Z(SL_2)` by absolute irreducibility). -/
theorem qsImage_simple [Finite F] (T : Subgroup (SpecialLinearGroup (Fin 2) F)) (hT : T ∈ QS F 2) :
    IsSimpleGroup (qsImage T) ∧ ¬ IsMulCommutative (qsImage T) := by
  obtain ⟨hperf, hsimp⟩ := hT.1
  have hker := qsHom_ker T hT.2
  let e : T ⧸ Subgroup.center T ≃* qsImage T :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      ((QuotientGroup.quotientKerEquivRange (qsHom T)).trans
        (MulEquiv.subgroupCongr (qsHom_range T)))
  haveI := hsimp
  refine ⟨e.symm.isSimpleGroup, fun hc => ?_⟩
  have hcen : ∀ t ∈ T, t ∈ Subgroup.center (SpecialLinearGroup (Fin 2) F) := by
    intro t ht
    rw [← hperf] at ht
    have hle : ⁅T, T⁆ ≤ Subgroup.center (SpecialLinearGroup (Fin 2) F) := by
     refine Subgroup.commutator_le.2 ?_
     intro g hg h hh
     have hgm : (⟨QuotientGroup.mk g, ⟨g, hg, rfl⟩⟩ : qsImage T) * ⟨QuotientGroup.mk h, ⟨h, hh, rfl⟩⟩
         = ⟨QuotientGroup.mk h, ⟨h, hh, rfl⟩⟩ * ⟨QuotientGroup.mk g, ⟨g, hg, rfl⟩⟩ :=
       hc.is_comm.comm _ _
     have := congrArg Subtype.val hgm
     simp only [Subgroup.coe_mul] at this
     show ⁅g, h⁆ ∈ _
     rw [← QuotientGroup.eq_one_iff]
     have h2 : ((QuotientGroup.mk ⁅g, h⁆ : PSL2MatrixGroup F)) =
         ⁅(QuotientGroup.mk g : PSL2MatrixGroup F), QuotientGroup.mk h⁆ := by
       simp [commutatorElement_def]
     rw [h2]
     exact (commutatorElement_eq_one_iff_mul_comm).2 this
    exact hle ht
  have hz : ∀ t : T, t ∈ Subgroup.center T := fun t =>
    Subgroup.mem_center_iff.2 fun g => Subtype.ext
      ((Subgroup.mem_center_iff.1 (hcen t t.2)) g.1)
  obtain ⟨x, hx⟩ := exists_ne (1 : T ⧸ Subgroup.center T)
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
  exact hx ((QuotientGroup.eq_one_iff t).2 (hz t))

end NikolovSegal.MS.Forms.AbsIrr
