module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleCompletionSeparation

@[expose] public section

open Group

namespace Submission.SisterBundleCoverEmbedding

open Submission.SisterBundleCompletionSeparation
open Submission.SisterBundleAbelianization
open Submission.SisterBundleCyclicCovers
open Submission.SisterBundleDegreeTwoObstruction
open Submission.SisterBundleMappingTorus
open Submission.SisterBundleModPower

noncomputable section

def baseScaleHom (m : ℕ) : Multiplicative ℤ →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative (zsmulAddGroupHom (m : ℤ))

@[simp] theorem baseScaleHom_toAdd (m : ℕ) (z : Multiplicative ℤ) :
    (baseScaleHom m z).toAdd = (m : ℤ) * z.toAdd := by
  simp [baseScaleHom]

theorem baseScaleHom_eq_powMonoidHom (m : ℕ) :
    baseScaleHom m =
      (powMonoidHom m : Multiplicative ℤ →* Multiplicative ℤ) := by
  ext z
  apply Multiplicative.toAdd.injective
  simp [baseScaleHom, zsmul_eq_mul, mul_comm]

theorem coverAction_scale (d m : ℕ) (z : Multiplicative ℤ) :
    ((zpowersHom (MulAut FibreGroup) (sisterMonodromyAut ^ (d * m))) z).toMonoidHom =
      ((zpowersHom (MulAut FibreGroup) (sisterMonodromyAut ^ d))
        (baseScaleHom m z)).toMonoidHom := by
  apply congrArg MulEquiv.toMonoidHom
  simp only [zpowersHom_apply, baseScaleHom_toAdd]
  have hdm : sisterMonodromyAut ^ (d * m) =
      sisterMonodromyAut ^ ((d * m : ℕ) : ℤ) := by
    rw [zpow_natCast]
  have hd : sisterMonodromyAut ^ d =
      sisterMonodromyAut ^ (d : ℤ) := by
    rw [zpow_natCast]
  rw [hdm, hd, ← zpow_mul, ← zpow_mul]
  congr 1
  push_cast
  ring

def cyclicCoverScaleHom (d m : ℕ) :
    CyclicCoverGroup (d * m) →* CyclicCoverGroup d :=
  SemidirectProduct.map (MonoidHom.id FibreGroup) (baseScaleHom m)
    (coverAction_scale d m)

@[simp] theorem cyclicCoverScaleHom_left (d m : ℕ)
    (g : CyclicCoverGroup (d * m)) :
    (cyclicCoverScaleHom d m g).left = g.left := by
  simp [cyclicCoverScaleHom]

@[simp] theorem cyclicCoverScaleHom_right (d m : ℕ)
    (g : CyclicCoverGroup (d * m)) :
    (cyclicCoverScaleHom d m g).right.toAdd =
      (m : ℤ) * g.right.toAdd := by
  simp [cyclicCoverScaleHom]

theorem cyclicCoverScaleHom_injective (d m : ℕ) (hm : m ≠ 0) :
    Function.Injective (cyclicCoverScaleHom d m) := by
  intro g h hgh
  apply SemidirectProduct.ext
  · simpa using congrArg SemidirectProduct.left hgh
  · apply Multiplicative.toAdd.injective
    have hr := congrArg (fun x : CyclicCoverGroup d ↦ x.right.toAdd) hgh
    simp only [cyclicCoverScaleHom_right] at hr
    exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hm) hr

def cyclicCoverBaseModHom (d m : ℕ) :
    CyclicCoverGroup d →* Multiplicative (ZMod m) :=
  (baseModHom m).comp SemidirectProduct.rightHom

theorem cyclicCoverBaseModHom_surjective (d m : ℕ) :
    Function.Surjective (cyclicCoverBaseModHom d m) := by
  intro a
  obtain ⟨z, hz⟩ := baseModHom_surjective m a
  refine ⟨SemidirectProduct.inr z, ?_⟩
  simpa [cyclicCoverBaseModHom] using hz

theorem cyclicCoverScaleHom_range (d m : ℕ) :
    (cyclicCoverScaleHom d m).range =
      (cyclicCoverBaseModHom d m).ker := by
  ext g
  constructor
  · rintro ⟨h, rfl⟩
    change baseModHom m (baseScaleHom m h.right) = 1
    rw [baseScaleHom_eq_powMonoidHom]
    rw [← MonoidHom.mem_ker, baseModHom_ker]
    exact ⟨h.right, rfl⟩
  · intro hg
    change baseModHom m g.right = 1 at hg
    have hright : g.right ∈
        (powMonoidHom m : Multiplicative ℤ →* Multiplicative ℤ).range := by
      rw [← baseModHom_ker]
      exact hg
    obtain ⟨z, hz⟩ := hright
    refine ⟨⟨g.left, z⟩, ?_⟩
    apply SemidirectProduct.ext
    · simp
    · change baseScaleHom m z = g.right
      rw [baseScaleHom_eq_powMonoidHom]
      exact hz

theorem cyclicCoverScaleHom_range_index (d m : ℕ) :
    (cyclicCoverScaleHom d m).range.index = m := by
  rw [cyclicCoverScaleHom_range, Subgroup.index_ker]
  have hrange : (cyclicCoverBaseModHom d m).range = ⊤ :=
    MonoidHom.range_eq_top.mpr (cyclicCoverBaseModHom_surjective d m)
  rw [hrange]
  calc
    Nat.card (↥(⊤ : Subgroup (Multiplicative (ZMod m)))) =
        Nat.card (Multiplicative (ZMod m)) :=
      Nat.card_congr Subgroup.topEquiv.toEquiv
    _ = Nat.card (ZMod m) := Nat.card_congr Multiplicative.toAdd
    _ = m := Nat.card_zmod m

theorem torsionHom_zmodTwo_eq_one_of_card_five (d : ℕ)
    (hcard : Nat.card (TorsionQuotient d) = 5)
    (f : TorsionQuotient d →* Multiplicative (ZMod 2)) :
    f = 1 := by
  rw [← MonoidHom.range_eq_bot_iff]
  apply Subgroup.eq_bot_of_card_eq
  apply Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 5 2)
  · simpa [hcard] using Subgroup.card_range_dvd f
  · have h := Subgroup.card_dvd_of_injective f.range.subtype
      Subtype.val_injective
    rw [show Nat.card (Multiplicative (ZMod 2)) = 2 by
      calc
        Nat.card (Multiplicative (ZMod 2)) = Nat.card (ZMod 2) :=
          Nat.card_congr Multiplicative.toAdd
        _ = 2 := Nat.card_zmod 2] at h
    exact h

theorem cyclicCover_fibreRestriction_zmodTwo_eq_one_of_card_five
    (d : ℕ) (hcard : Nat.card (TorsionQuotient d) = 5)
    (q : CyclicCoverGroup d →* Multiplicative (ZMod 2)) :
    q.comp SemidirectProduct.inl = 1 := by
  calc
    q.comp SemidirectProduct.inl =
        (fibreTorsionFactor d q).comp (fibreTorsionQuotientHom d) :=
      (fibreTorsionFactor_comp_fibreTorsionQuotientHom d q).symm
    _ = 1 := by
      rw [torsionHom_zmodTwo_eq_one_of_card_five d hcard
        (fibreTorsionFactor d q)]
      rfl

theorem cyclicCover_baseRestriction_surjective_of_fibreRestriction_eq_one
    (d : ℕ) (q : CyclicCoverGroup d →* Multiplicative (ZMod 2))
    (hq : Function.Surjective q)
    (hfibre : q.comp SemidirectProduct.inl = 1) :
    Function.Surjective (q.comp SemidirectProduct.inr) := by
  intro y
  obtain ⟨g, rfl⟩ := hq y
  refine ⟨g.right, ?_⟩
  calc
    (q.comp SemidirectProduct.inr) g.right =
        q (SemidirectProduct.inl g.left) *
          q (SemidirectProduct.inr g.right) := by
      have hleft := DFunLike.congr_fun hfibre g.left
      simpa using congrArg
        (fun x ↦ x * q (SemidirectProduct.inr g.right)) hleft.symm
    _ = q (SemidirectProduct.inl g.left *
          SemidirectProduct.inr g.right) := by
      rw [map_mul]
    _ = q g := by
      congr 1
      apply SemidirectProduct.ext <;> simp

theorem surjective_mint_zmodTwo_eq_baseModHom
    (f : Multiplicative ℤ →* Multiplicative (ZMod 2))
    (hf : Function.Surjective f) :
    f = baseModHom 2 := by
  apply MonoidHom.ext_mint
  apply Multiplicative.toAdd.injective
  let g : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hgen_ne : f g ≠ 1 := by
    intro hgen
    have hf_one : f = 1 := by
      apply MonoidHom.ext_mint
      exact hgen
    have hone : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
      intro h
      have h' := congrArg Multiplicative.toAdd h
      norm_num at h'
    obtain ⟨z, hz⟩ := hf (Multiplicative.ofAdd (1 : ZMod 2))
    apply hone
    calc
      Multiplicative.ofAdd (1 : ZMod 2) = f z := hz.symm
      _ = (1 : Multiplicative ℤ →* Multiplicative (ZMod 2)) z := by
        rw [hf_one]
      _ = 1 := rfl
  have hgenAdd_ne : (f g).toAdd ≠ 0 := by
    intro hzero
    apply hgen_ne
    apply Multiplicative.toAdd.injective
    exact hzero
  calc
    (f (Multiplicative.ofAdd 1)).toAdd = 1 :=
      Fin.eq_one_of_ne_zero _ hgenAdd_ne
    _ = ((baseModHom 2) (Multiplicative.ofAdd 1)).toAdd := by
      norm_num [baseModHom]

theorem surjective_cyclicCover_zmodTwo_eq_baseMod_of_card_five
    (d : ℕ) (hcard : Nat.card (TorsionQuotient d) = 5)
    (q : CyclicCoverGroup d →* Multiplicative (ZMod 2))
    (hq : Function.Surjective q) :
    q = cyclicCoverBaseModHom d 2 := by
  have hfibre : q.comp SemidirectProduct.inl = 1 :=
    cyclicCover_fibreRestriction_zmodTwo_eq_one_of_card_five d hcard q
  have hbaseSurj : Function.Surjective
      (q.comp SemidirectProduct.inr) :=
    cyclicCover_baseRestriction_surjective_of_fibreRestriction_eq_one
      d q hq hfibre
  have hbase : q.comp SemidirectProduct.inr = baseModHom 2 :=
    surjective_mint_zmodTwo_eq_baseModHom
      (q.comp SemidirectProduct.inr) hbaseSurj
  apply SemidirectProduct.hom_ext
  · rw [hfibre]
    ext x
    simp [cyclicCoverBaseModHom]
  · rw [hbase]
    ext z
    simp [cyclicCoverBaseModHom]

theorem surjective_cyclicCover_one_zmodTwo_eq_baseMod
    (q : CyclicCoverGroup 1 →* Multiplicative (ZMod 2))
    (hq : Function.Surjective q) :
    q = cyclicCoverBaseModHom 1 2 :=
  surjective_cyclicCover_zmodTwo_eq_baseMod_of_card_five 1
    torsionQuotient_one_natCard q hq

theorem surjective_cyclicCover_two_zmodTwo_eq_baseMod
    (q : CyclicCoverGroup 2 →* Multiplicative (ZMod 2))
    (hq : Function.Surjective q) :
    q = cyclicCoverBaseModHom 2 2 :=
  surjective_cyclicCover_zmodTwo_eq_baseMod_of_card_five 2
    torsionQuotient_two_natCard q hq

theorem indexTwoSubgroup_eq_cyclicCoverScaleHom_range_of_card_five
    (d : ℕ) (hcard : Nat.card (TorsionQuotient d) = 5)
    (H : Subgroup (CyclicCoverGroup d)) (hindex : H.index = 2) :
    H = (cyclicCoverScaleHom d 2).range := by
  letI : H.Normal := Subgroup.normal_of_index_eq_two hindex
  have hquotCard : Nat.card (CyclicCoverGroup d ⧸ H) = 2 := by
    rw [← H.index_eq_card]
    exact hindex
  letI : IsCyclic (CyclicCoverGroup d ⧸ H) :=
    isCyclic_of_prime_card hquotCard
  have htargetCard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    calc
      Nat.card (Multiplicative (ZMod 2)) = Nat.card (ZMod 2) :=
        Nat.card_congr Multiplicative.toAdd
      _ = 2 := Nat.card_zmod 2
  let e : (CyclicCoverGroup d ⧸ H) ≃*
      Multiplicative (ZMod 2) :=
    mulEquivOfCyclicCardEq (hquotCard.trans htargetCard.symm)
  let q : CyclicCoverGroup d →* Multiplicative (ZMod 2) :=
    e.toMonoidHom.comp (QuotientGroup.mk' H)
  have hqSurj : Function.Surjective q :=
    e.surjective.comp (QuotientGroup.mk'_surjective H)
  have hq : q = cyclicCoverBaseModHom d 2 :=
    surjective_cyclicCover_zmodTwo_eq_baseMod_of_card_five
      d hcard q hqSurj
  calc
    H = (QuotientGroup.mk' H).ker := (QuotientGroup.ker_mk' H).symm
    _ = q.ker := by
      dsimp only [q]
      exact (MonoidHom.ker_mulEquiv_comp
        (QuotientGroup.mk' H) e).symm
    _ = (cyclicCoverBaseModHom d 2).ker := congrArg MonoidHom.ker hq
    _ = (cyclicCoverScaleHom d 2).range :=
      (cyclicCoverScaleHom_range d 2).symm

theorem indexTwoSubgroup_cyclicCover_one_unique
    (H : Subgroup (CyclicCoverGroup 1)) (hindex : H.index = 2) :
    H = (cyclicCoverScaleHom 1 2).range :=
  indexTwoSubgroup_eq_cyclicCoverScaleHom_range_of_card_five 1
    torsionQuotient_one_natCard H hindex

theorem indexTwoSubgroup_cyclicCover_two_unique
    (H : Subgroup (CyclicCoverGroup 2)) (hindex : H.index = 2) :
    H = (cyclicCoverScaleHom 2 2).range :=
  indexTwoSubgroup_eq_cyclicCoverScaleHom_range_of_card_five 2
    torsionQuotient_two_natCard H hindex

end

end Submission.SisterBundleCoverEmbedding

