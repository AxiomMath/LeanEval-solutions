module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicOpen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicDiv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicNat

set_option maxSynthPendingDepth 3

/-!
# `PicMrow`: the divisor `π_W^* β` of the pullback of a prime divisor and its coefficients `mrow`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup GraphModel.instField GraphModel.instAlg

section

variable {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsIntegral C]
  [IsLocallyNoetherian C] [IsNoetherian C]

/-- The Weil divisor `g^* b` of the pullback of the prime divisor `b` along `g`. -/
def pullDiv (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)) (g : C ⟶ Y)
    (hgen : ∀ b : PrimeDivisor Y, g (genericPoint C) ∉ closure {b.genericPoint})
    (b : PrimeDivisor Y) : WeilDivisor C :=
  effectiveCartierWeilDivisor ((∏ x ∈ ({b} : Finset (PrimeDivisor Y)), x.idealSheaf ^ (1 : ℕ)).comap g)
    (isEffectiveCartier_comap_prod hY g {b} (fun _ => 1) (by simpa using hgen b))

/-- The coefficient of `g^* b` at `Z` vanishes unless `g(Z)` lies on `b`. -/
theorem pullDiv_apply_ne_zero (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))
    (g : C ⟶ Y) (hgen : ∀ b : PrimeDivisor Y, g (genericPoint C) ∉ closure {b.genericPoint})
    (b : PrimeDivisor Y) (Z : PrimeDivisor C) (h : (pullDiv hY g hgen b).1 Z ≠ 0) :
    b.genericPoint ⤳ g Z.genericPoint := by
  by_contra hns
  apply h
  have htop : IdealSheafData.stalk ((∏ x ∈ ({b} : Finset (PrimeDivisor Y)), x.idealSheaf ^ (1 : ℕ)).comap g)
      Z.genericPoint = Ideal.span {1} := by
    rw [IdealSheafData.stalk_comap, stalk_prod_idealSheaf_eq_top {b} (fun _ => 1) (g Z.genericPoint)
      (by simpa [specializes_iff_mem_closure] using hns), Ideal.map_top, Ideal.span_singleton_one]
  rw [pullDiv, effectiveCartierWeilDivisor_apply_of_stalk_eq_span _ _ Z 1 htop]
  simp


section

variable {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]

/-- A Weil divisor supported on finitely many (distinct) prime divisors is the corresponding finite
combination. -/
theorem weilDivisor_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (D : WeilDivisor C)
    (Z : ι → PrimeDivisor C) (hinj : Function.Injective Z)
    (hsupp : ∀ Z' : PrimeDivisor C, D.1 Z' ≠ 0 → Z' ∈ Set.range Z) :
    D = ∑ i, D.1 (Z i) • (Z i).toWeilDivisor := by
  refine Subtype.ext (funext fun Z' => ?_)
  rw [AddSubgroup.val_finset_sum, Finset.sum_apply]
  simp only [AddSubgroup.coe_zsmul, Pi.smul_apply, smul_eq_mul]
  by_cases hZ : Z' ∈ Set.range Z
  · obtain ⟨i₀, rfl⟩ := hZ
    rw [Finset.sum_eq_single i₀]
    · rw [PrimeDivisor.toWeilDivisor_val_self, mul_one]
    · intro i _ hi
      rw [PrimeDivisor.toWeilDivisor_val_of_ne (fun h => hi (hinj h).symm), mul_zero]
    · simp
  · rw [Finset.sum_eq_zero, ← not_ne_iff.1 (fun h => hZ (hsupp Z' h))]
    intro i _
    rw [PrimeDivisor.toWeilDivisor_val_of_ne (fun h => hZ ⟨i, h.symm⟩), mul_zero]

end


section

variable {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsIntegral C]
  [IsLocallyNoetherian C] [IsNoetherian C]

/-- The coefficient of `E_i` in `g^* β`. -/
def mrowOf (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)) (g : C ⟶ Y)
    (hgen : ∀ b : PrimeDivisor Y, g (genericPoint C) ∉ closure {b.genericPoint})
    {r : ℕ} (η : Fin r → CodimOne C) (β : CodimOne Y) (i : Fin r) : ℤ :=
  (pullDiv hY g hgen (codimOneEquivPrimeDivisor Y β)).1 (codimOneEquivPrimeDivisor C (η i))

/-- **(H2)** If `g^* β` is supported on the distinct prime divisors `η_i`, then `c₁(g^* 𝒪(β)) =
Σ mrow β i [η_i]`. -/
theorem c1_pullback_eq_sum (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))
    (g : C ⟶ Y) (hgen : ∀ b : PrimeDivisor Y, g (genericPoint C) ∉ closure {b.genericPoint})
    {r : ℕ} (η : Fin r → CodimOne C) (hηinj : Function.Injective η) (β : CodimOne Y)
    (hsupp : ∀ w : CodimOne C, (codimOneEquivPrimeDivisor Y β).genericPoint ⤳ g w.1 →
      ∃ i, w = η i) :
    ∃ y0 : Y.picardGroup, picardToWeilDivisorClassGroup Y y0 = ptClass β ∧
      picardToWeilDivisorClassGroup C (Stacks.SheafOfModules.pullbackPicardHom g y0) =
        ∑ i, mrowOf hY g hgen η β i • ptClass (η i) := by
  classical
  obtain ⟨y0, h1, h2⟩ := c1_pullback_prod hY g {codimOneEquivPrimeDivisor Y β} (fun _ => 1)
    (by simpa using hgen (codimOneEquivPrimeDivisor Y β))
  refine ⟨y0, by simpa [ptClass] using h1, ?_⟩
  rw [h2]
  have hD := weilDivisor_eq_sum (pullDiv hY g hgen (codimOneEquivPrimeDivisor Y β))
    (fun i => codimOneEquivPrimeDivisor C (η i))
    (fun i j hij => hηinj ((codimOneEquivPrimeDivisor C).injective hij)) (by
      intro Z' hZ'
      have := pullDiv_apply_ne_zero hY g hgen _ Z' hZ'
      obtain ⟨i, hi⟩ := hsupp ((codimOneEquivPrimeDivisor C).symm Z') (by
        simpa [codimOneEquivPrimeDivisor_symm_apply] using this)
      exact ⟨i, by
        show codimOneEquivPrimeDivisor C (η i) = Z'
        rw [← hi]; exact (codimOneEquivPrimeDivisor C).apply_symm_apply Z'⟩)
  change ((effectiveCartierWeilDivisor _ _ : WeilDivisor C) : weilDivisorClassGroup C) = _
  have hD' : (effectiveCartierWeilDivisor ((∏ x ∈ ({codimOneEquivPrimeDivisor Y β} : Finset (PrimeDivisor Y)),
      x.idealSheaf ^ (1 : ℕ)).comap g) (isEffectiveCartier_comap_prod hY g _ (fun _ => 1)
        (by simpa using hgen (codimOneEquivPrimeDivisor Y β))) : WeilDivisor C) =
      ∑ i, mrowOf hY g hgen η β i • (codimOneEquivPrimeDivisor C (η i)).toWeilDivisor := hD
  rw [hD']
  simp [ptClass, map_sum]

end


section

variable {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNoetherian Y] [IsIntegral C]
  [IsLocallyNoetherian C] [IsNoetherian C]

/-- Restriction of Weil divisor classes along an isomorphism is injective. -/
theorem restrictClass_iso_injective (e : C ≅ Y) :
    Function.Injective (OpenWeilRestriction.restrictClass e.hom) := by
  haveI : IsDominant e.hom := inferInstance
  rw [← AddMonoidHom.ker_eq_bot_iff]
  have := OpenWeilRestriction.ker_restrictClass e.hom (ι := Empty) (fun i => i.elim)
    (fun i => i.elim) (by
      intro Z'
      simp only [Set.range_eq_empty, Set.mem_empty_iff_false, iff_false, not_not]
      rw [OpenWeilRestriction.mem_range_primeDivisorMap_iff]
      exact (Surjective.surj (f := e.hom)) _)
  rw [this]
  simp

end



open Classical in
theorem primeWeil_eq_toWeilDivisor {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNoetherian Y] (Z : PrimeDivisor Y) : OpenWeilRestriction.primeWeil Z = Z.toWeilDivisor := by
  refine Subtype.ext (funext fun Z' => ?_)
  rw [OpenWeilRestriction.primeWeil_apply]
  by_cases h : Z' = Z
  · subst h; rw [if_pos rfl, PrimeDivisor.toWeilDivisor_val_self]
  · rw [if_neg h, PrimeDivisor.toWeilDivisor_val_of_ne h]

section

variable {Y C Y0 C0 : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNoetherian Y]
  [IsIntegral C] [IsLocallyNoetherian C] [IsNoetherian C]
  [IsIntegral Y0] [IsLocallyNoetherian Y0] [IsNoetherian Y0]
  [IsIntegral C0] [IsLocallyNoetherian C0] [IsNoetherian C0]

/-- **(H1) abstract.**  Let `j : C₀ ⟶ C`, `k : Y₀ ⟶ Y` be dominant open immersions, `e : C₀ ≅ Y₀` with
`j ≫ g = e ≫ k`, the `η_i` outside the image of `j` and `F` the codimension-one points of `Y`
outside the image of `k`.  A relation `c₁(g^* y) + Σ c_i [η_i] = 0` forces `c₁(y)` into the
span of the classes of the points of `F`. -/
theorem H1_abstract (g : C ⟶ Y) (j : C0 ⟶ C) (k : Y0 ⟶ Y) (e : C0 ≅ Y0) [IsOpenImmersion j]
    [IsDominant j] [IsOpenImmersion k] [IsDominant k] (he : j ≫ g = e.hom ≫ k)
    {r : ℕ} (η : Fin r → CodimOne C) (hη : ∀ i, (η i).1 ∉ Set.range j)
    (F : Finset (CodimOne Y)) (hF : ∀ b : CodimOne Y, b ∈ F ↔ b.1 ∉ Set.range k)
    (y : Y.picardGroup) (c : Fin r → ℤ)
    (h : picardToWeilDivisorClassGroup C (Stacks.SheafOfModules.pullbackPicardHom g y) +
        ∑ i, c i • ptClass (η i) = 0) :
    ∃ a : CodimOne Y → ℤ, picardToWeilDivisorClassGroup Y y = ∑ β ∈ F, a β • ptClass β := by
  classical
  have h1 := congrArg (OpenWeilRestriction.restrictClass j) h
  rw [map_add, map_zero, map_sum] at h1
  have hη0 : ∀ i, OpenWeilRestriction.restrictClass j (c i • ptClass (η i)) = 0 := by
    intro i
    rw [map_zsmul]
    convert smul_zero (c i)
    change OpenWeilRestriction.restrictClass j
      ((codimOneEquivPrimeDivisor C (η i)).toWeilDivisor : weilDivisorClassGroup C) = 0
    rw [OpenWeilRestriction.restrictClass_mk]
    have : OpenWeilRestriction.restrictWeil j (codimOneEquivPrimeDivisor C (η i)).toWeilDivisor = 0 := by
      refine Subtype.ext (funext fun W => ?_)
      rw [OpenWeilRestriction.restrictWeil_apply]
      refine PrimeDivisor.toWeilDivisor_val_of_ne (fun hW => ?_)
      apply hη i
      have : (codimOneEquivPrimeDivisor C (η i)) ∈ Set.range (OpenWeilRestriction.primeDivisorMap j) :=
        ⟨W, hW⟩
      rw [OpenWeilRestriction.mem_range_primeDivisorMap_iff] at this
      simpa [genericPoint_codimOneEquivPrimeDivisor] using this
    rw [this]; rfl
  have hres : OpenWeilRestriction.restrictClass j
      (picardToWeilDivisorClassGroup C (Stacks.SheafOfModules.pullbackPicardHom g y)) =
      OpenWeilRestriction.restrictClass e.hom
        (OpenWeilRestriction.restrictClass k (picardToWeilDivisorClassGroup Y y)) := by
    rw [restrictClass_picardToWeilDivisorClassGroup j, ← pullbackPicardHom_comp_apply, he,
      pullbackPicardHom_comp_apply, ← restrictClass_picardToWeilDivisorClassGroup e.hom,
      ← restrictClass_picardToWeilDivisorClassGroup k]
  rw [Finset.sum_eq_zero fun i _ => hη0 i, add_zero, hres] at h1
  have h2 : OpenWeilRestriction.restrictClass k (picardToWeilDivisorClassGroup Y y) = 0 :=
    restrictClass_iso_injective e (by rw [h1, map_zero])
  have hker := OpenWeilRestriction.ker_restrictClass k (ι := F)
    (fun b => codimOneEquivPrimeDivisor Y b.1)
    (fun a b hab => Subtype.ext ((codimOneEquivPrimeDivisor Y).injective hab ▸ rfl)) (by
      intro Z'
      rw [OpenWeilRestriction.mem_range_primeDivisorMap_iff]
      constructor
      · intro hZ'
        refine ⟨⟨(codimOneEquivPrimeDivisor Y).symm Z', (hF _).2 ?_⟩, by simp⟩
        simpa [codimOneEquivPrimeDivisor_symm_apply] using hZ'
      · rintro ⟨b, rfl⟩
        have := (hF b.1).1 b.2
        simpa [genericPoint_codimOneEquivPrimeDivisor] using this)
  have hmem : picardToWeilDivisorClassGroup Y y ∈ (OpenWeilRestriction.restrictClass k).ker := h2
  rw [hker, AddSubgroup.mem_closure_range_iff_of_fintype] at hmem
  obtain ⟨a, ha⟩ := hmem
  refine ⟨fun β => if h : β ∈ F then a ⟨β, h⟩ else 0, ?_⟩
  refine Eq.trans ha ?_
  rw [← Finset.sum_coe_sort F]
  refine Finset.sum_congr rfl fun b _ => ?_
  show a b • _ = (if h : (b : CodimOne Y) ∈ F then a ⟨b, h⟩ else 0) • _
  rw [dif_pos b.2, primeWeil_eq_toWeilDivisor]
  rfl

end

end

end KLOS.Lsim

end
