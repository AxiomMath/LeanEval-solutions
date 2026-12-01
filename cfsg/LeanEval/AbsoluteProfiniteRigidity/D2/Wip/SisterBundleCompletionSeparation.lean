module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleModPower
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleDegreeTwoObstruction
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CompletionReconstruct
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CompletionSurjection

@[expose] public section

open CategoryTheory Group
open AbsoluteProfiniteRigidity

namespace Submission.SisterBundleCompletionSeparation

open Submission.Section7PowerAbelianizationWitness
open Submission.SisterBundleAbelianization
open Submission.SisterBundleCyclicCovers
open Submission.SisterBundleMappingTorus
open Submission.SisterBundleModPower
open Submission.SisterBundleDegreeTwoObstruction
open AbsoluteProfiniteRigidity.CompletionReconstruct
open AbsoluteProfiniteRigidity.CompletionSurjection

noncomputable section

theorem sisterMonodromy_sub_one_det :
    (sisterMonodromy - 1).det = 5 := by
  rw [show sisterMonodromy = sisterMonodromy ^ 1 by simp]
  rw [sisterMonodromy_pow_sub_one_det, sisterMonodromy_trace]
  norm_num [traceMagnitude]

theorem torsionLattice_one_finite : Finite (TorsionLattice 1) := by
  exact
    Submission.SisterBundleDegreeTwoObstruction.torsionLattice_finite_of_det_ne_zero
      1 (by
        simp only [pow_one]
        rw [sisterMonodromy_sub_one_det]
        norm_num)

theorem torsionQuotient_one_finite : Finite (TorsionQuotient 1) := by
  exact @Finite.of_injective (TorsionQuotient 1) (TorsionLattice 1)
    torsionLattice_one_finite Multiplicative.toAdd
    Multiplicative.toAdd.injective

theorem torsionLattice_one_natCard : Nat.card (TorsionLattice 1) = 5 := by
  rw [torsionLattice_natCard 1]
  · rw [show sisterMonodromy ^ 1 = sisterMonodromy by simp,
      sisterMonodromy_sub_one_det]
    norm_num
  · rw [show sisterMonodromy ^ 1 = sisterMonodromy by simp,
      sisterMonodromy_sub_one_det]
    norm_num

theorem torsionQuotient_one_natCard :
    Nat.card (TorsionQuotient 1) = 5 := by
  calc
    Nat.card (TorsionQuotient 1) = Nat.card (TorsionLattice 1) :=
      Nat.card_congr Multiplicative.toAdd
    _ = 5 := torsionLattice_one_natCard

theorem range_pow_prod (A B : Type*) [CommGroup A] [CommGroup B]
    (n : ℕ) :
    (powMonoidHom n : A × B →* A × B).range =
      (powMonoidHom n : A →* A).range.prod
        (powMonoidHom n : B →* B).range := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.1, rfl⟩, ⟨y.2, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨(a, b), ?_⟩
    ext
    · exact ha
    · exact hb

def quotientPowProdEquiv (A B : Type*) [CommGroup A] [CommGroup B]
    (n : ℕ) :
    (A × B) ⧸ (powMonoidHom n : A × B →* A × B).range ≃*
      (A ⧸ (powMonoidHom n : A →* A).range) ×
        (B ⧸ (powMonoidHom n : B →* B).range) :=
  (QuotientGroup.quotientMulEquivOfEq (range_pow_prod A B n)).trans
    (QuotientGroup.prodMulEquiv
      (powMonoidHom n : A →* A).range
      (powMonoidHom n : B →* B).range)

def cyclicCoverModPowerProductEquiv (d n : ℕ) :
    ModPowerAbelianization (CyclicCoverGroup d) n ≃*
      ((TorsionQuotient d ⧸
          (powMonoidHom n : TorsionQuotient d →*
            TorsionQuotient d).range) ×
        (Multiplicative ℤ ⧸
          (powMonoidHom n : Multiplicative ℤ →*
            Multiplicative ℤ).range)) :=
  (QuotientGroup.congr
      (powMonoidHom n : Abelianization (CyclicCoverGroup d) →*
        Abelianization (CyclicCoverGroup d)).range
      (powMonoidHom n : TorsionQuotient d × Multiplicative ℤ →*
        TorsionQuotient d × Multiplicative ℤ).range
      (cyclicCoverAbelianizationEquiv d)
      (MulEquiv.map_range_powMonoidHom
        (cyclicCoverAbelianizationEquiv d) n)).trans
    (quotientPowProdEquiv (TorsionQuotient d) (Multiplicative ℤ) n)

theorem baseModHom_ker (n : ℕ) :
    (baseModHom n).ker =
      (powMonoidHom n : Multiplicative ℤ →* Multiplicative ℤ).range := by
  ext x
  rw [MonoidHom.mem_ker]
  constructor
  · intro hx
    have hx' : ((x.toAdd : ℤ) : ZMod n) = 0 := by
      exact congrArg Multiplicative.toAdd hx
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx'
    rcases hx' with ⟨a, ha⟩
    refine ⟨Multiplicative.ofAdd a, ?_⟩
    apply Multiplicative.toAdd.injective
    simpa [ha, mul_comm] using rfl
  · rintro ⟨y, rfl⟩
    change (baseModHom n) (y ^ n) = 1
    rw [map_pow]
    apply Multiplicative.toAdd.injective
    change n • (baseModHom n y).toAdd = 0
    exact ZModModule.char_nsmul_eq_zero n (baseModHom n y).toAdd

def integerPowQuotientEquivZMod (n : ℕ) :
    (Multiplicative ℤ ⧸
      (powMonoidHom n : Multiplicative ℤ →* Multiplicative ℤ).range) ≃*
        Multiplicative (ZMod n) :=
  let S :=
    (powMonoidHom n : Multiplicative ℤ →* Multiplicative ℤ).range
  let hS : S ≤ (baseModHom n).ker := by
    rw [baseModHom_ker]
  let f : (Multiplicative ℤ ⧸ S) →* Multiplicative (ZMod n) :=
    QuotientGroup.lift S (baseModHom n) hS
  MulEquiv.ofBijective f ⟨
    (QuotientGroup.injective_lift_iff S (baseModHom n) hS).2
      (baseModHom_ker n).symm,
    QuotientGroup.lift_surjective_of_surjective S (baseModHom n)
      (baseModHom_surjective n) hS⟩

theorem integerPowQuotient_natCard (n : ℕ) :
    Nat.card
        (Multiplicative ℤ ⧸
          (powMonoidHom n : Multiplicative ℤ →*
            Multiplicative ℤ).range) = n := by
  calc
    Nat.card
        (Multiplicative ℤ ⧸
          (powMonoidHom n : Multiplicative ℤ →*
            Multiplicative ℤ).range) =
        Nat.card (Multiplicative (ZMod n)) :=
      Nat.card_congr (integerPowQuotientEquivZMod n).toEquiv
    _ = Nat.card (ZMod n) := Nat.card_congr Multiplicative.toAdd
    _ = n := Nat.card_zmod n

theorem torsionQuotient_one_powQuotient_natCard_le_five (n : ℕ) :
    Nat.card
        (TorsionQuotient 1 ⧸
          (powMonoidHom n : TorsionQuotient 1 →*
            TorsionQuotient 1).range) ≤ 5 := by
  have hdvd := Subgroup.card_quotient_dvd_card
    (powMonoidHom n : TorsionQuotient 1 →*
      TorsionQuotient 1).range
  rw [torsionQuotient_one_natCard] at hdvd
  exact Nat.le_of_dvd (by norm_num) hdvd

theorem cyclicCover_one_modPower_natCard_le (n : ℕ) :
    Nat.card (ModPowerAbelianization (CyclicCoverGroup 1) n) ≤
      5 * n := by
  calc
    Nat.card (ModPowerAbelianization (CyclicCoverGroup 1) n) =
        Nat.card
          ((TorsionQuotient 1 ⧸
              (powMonoidHom n : TorsionQuotient 1 →*
                TorsionQuotient 1).range) ×
            (Multiplicative ℤ ⧸
              (powMonoidHom n : Multiplicative ℤ →*
                Multiplicative ℤ).range)) :=
      Nat.card_congr (cyclicCoverModPowerProductEquiv 1 n).toEquiv
    _ = Nat.card
          (TorsionQuotient 1 ⧸
            (powMonoidHom n : TorsionQuotient 1 →*
              TorsionQuotient 1).range) *
        Nat.card
          (Multiplicative ℤ ⧸
            (powMonoidHom n : Multiplicative ℤ →*
              Multiplicative ℤ).range) := Nat.card_prod _ _
    _ ≤ 5 * n := Nat.mul_le_mul
      (torsionQuotient_one_powQuotient_natCard_le_five n)
      (le_of_eq (integerPowQuotient_natCard n))

theorem cyclicCover_one_modPower_card_lt_degree_ge_three
    {d : ℕ} (hd : 3 ≤ d) :
    Nat.card (ModPowerAbelianization (CyclicCoverGroup 1)
        (Nat.card (TorsionQuotient d))) <
      Nat.card (ModPowerAbelianization (CyclicCoverGroup d)
        (Nat.card (TorsionQuotient d))) := by
  letI : Finite (TorsionQuotient d) := torsionQuotient_finite hd
  have hfive : 5 < Nat.card (TorsionQuotient d) :=
    torsionQuotient_natCard_gt_five hd
  calc
    Nat.card (ModPowerAbelianization (CyclicCoverGroup 1)
        (Nat.card (TorsionQuotient d))) ≤
        5 * Nat.card (TorsionQuotient d) :=
      cyclicCover_one_modPower_natCard_le _
    _ < Nat.card (TorsionQuotient d) *
          Nat.card (TorsionQuotient d) := by
      exact Nat.mul_lt_mul_of_pos_right hfive (by omega)
    _ ≤ Nat.card (ModPowerAbelianization (CyclicCoverGroup d)
          (Nat.card (TorsionQuotient d))) :=
      torsionQuotient_card_sq_le_modPowerAbelianization d

theorem no_mulEquiv_cyclicCover_one_degree_ge_three
    {d : ℕ} (hd : 3 ≤ d) :
    ¬ Nonempty (CyclicCoverGroup 1 ≃* CyclicCoverGroup d) := by
  rintro ⟨e⟩
  exact (Nat.ne_of_lt
      (cyclicCover_one_modPower_card_lt_degree_ge_three hd))
    (modPowerAbelianization_natCard_eq e
      (Nat.card (TorsionQuotient d)))

theorem transport_finite_surjection
    {G H Q : Type} [Group G] [Group H] [Group Q] [Finite Q]
    (e : profiniteCompletion G ≃ₜ* profiniteCompletion H)
    (q : H →* Q) (hq : Function.Surjective q) :
    ∃ r : G →* Q, Function.Surjective r := by
  let E := ProfiniteGrp.ContinuousMulEquiv.toProfiniteGrpIso e
  let F : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) ⟶
      ProfiniteGrp.ProfiniteCompletion.completion (.mk Q) :=
    E.hom ≫ completionMap q
  have hFsurjective : Function.Surjective F :=
    (completionMap_surjective q hq).comp e.surjective
  let etaG : G →* ProfiniteGrp.ProfiniteCompletion.completion (.mk G) :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let rCompletion : G →*
      ProfiniteGrp.ProfiniteCompletion.completion (.mk Q) :=
    F.hom.toMonoidHom.comp etaG
  have hrDense : DenseRange rCompletion := by
    have h := hFsurjective.denseRange.comp
      (ProfiniteGrp.ProfiniteCompletion.denseRange (.mk G))
      F.hom.continuous_toFun
    change DenseRange (F ∘ ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G))
    exact h
  let eQ := finiteMulEquivCompletion Q
  letI : Finite (profiniteCompletion Q) :=
    Finite.of_injective eQ.symm eQ.symm.injective
  have hrClosed : IsClosed (Set.range rCompletion) :=
    (Set.finite_univ.subset (Set.subset_univ _)).isClosed
  have hrSurjective : Function.Surjective rCompletion := by
    rw [← Set.range_eq_univ, ← closure_eq_iff_isClosed.mpr hrClosed,
      hrDense.closure_range]
  let r : G →* Q := eQ.symm.toMonoidHom.comp rCompletion
  exact ⟨r, eQ.symm.surjective.comp hrSurjective⟩

theorem transport_finite_surjection_of_continuous_composite
    {G H Q : Type} [Group G] [Group H] [Group Q] [Finite Q]
    (e : profiniteCompletion G ≃* profiniteCompletion H)
    (q : H →* Q) (hq : Function.Surjective q)
    (hcontinuous : Continuous
      ((completionMap q).hom.toMonoidHom.comp e.toMonoidHom)) :
    ∃ r : G →* Q, Function.Surjective r := by
  let F : profiniteCompletion G →* profiniteCompletion Q :=
    (completionMap q).hom.toMonoidHom.comp e.toMonoidHom
  have hFsurjective : Function.Surjective F :=
    (completionMap_surjective q hq).comp e.surjective
  let etaG : G →* profiniteCompletion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let rCompletion : G →* profiniteCompletion Q := F.comp etaG
  have hrDense : DenseRange rCompletion := by
    have h := hFsurjective.denseRange.comp
      (ProfiniteGrp.ProfiniteCompletion.denseRange (.mk G))
      hcontinuous
    change DenseRange
      (F ∘ ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G))
    exact h
  let eQ := finiteMulEquivCompletion Q
  letI : Finite (profiniteCompletion Q) :=
    Finite.of_injective eQ.symm eQ.symm.injective
  have hrClosed : IsClosed (Set.range rCompletion) :=
    (Set.finite_univ.subset (Set.subset_univ _)).isClosed
  have hrSurjective : Function.Surjective rCompletion := by
    rw [← Set.range_eq_univ, ← closure_eq_iff_isClosed.mpr hrClosed,
      hrDense.closure_range]
  let r : G →* Q := eQ.symm.toMonoidHom.comp rCompletion
  exact ⟨r, eQ.symm.surjective.comp hrSurjective⟩

def modPowerQuotientHom (G : Type) [Group G] (n : ℕ) :
    G →* ModPowerAbelianization G n :=
  (QuotientGroup.mk'
    (powMonoidHom n : Abelianization G →* Abelianization G).range).comp
    Abelianization.of

theorem modPowerQuotientHom_surjective (G : Type) [Group G] (n : ℕ) :
    Function.Surjective (modPowerQuotientHom G n) :=
  (QuotientGroup.mk'_surjective _).comp QuotientGroup.mk_surjective

theorem modPowerAbelianization_card_le_of_completion_equiv
    {G H : Type} [Group G] [Group H]
    {n : ℕ} [Finite (ModPowerAbelianization G n)]
    [Finite (ModPowerAbelianization H n)]
    (e : profiniteCompletion G ≃* profiniteCompletion H)
    (hcontinuous : Continuous
      ((completionMap (modPowerQuotientHom H n)).hom.toMonoidHom.comp
        e.toMonoidHom)) :
    Nat.card (ModPowerAbelianization H n) ≤
      Nat.card (ModPowerAbelianization G n) := by
  obtain ⟨r, hr⟩ :=
    transport_finite_surjection_of_continuous_composite e
      (modPowerQuotientHom H n) (modPowerQuotientHom_surjective H n)
      hcontinuous
  have hrAb : Function.Surjective (Abelianization.lift r) := by
    intro y
    obtain ⟨x, hx⟩ := hr y
    exact ⟨Abelianization.of x, by
      simpa only [Abelianization.lift_apply_of] using hx⟩
  obtain ⟨rbar, hrbar⟩ :=
    exists_surjective_modPowerAbelianization_lift
      (modPowerAbelianization_pow_eq_one H n)
      (Abelianization.lift r) hrAb
  exact Nat.card_le_card_of_surjective rbar hrbar

def ModPowerCompletionCompatibility
    {G H : Type} [Group G] [Group H]
    (e : profiniteCompletion G ≃* profiniteCompletion H)
    (n : ℕ) : Prop :=
  Continuous
      ((completionMap (modPowerQuotientHom H n)).hom.toMonoidHom.comp
        e.toMonoidHom) ∧
    Continuous
      ((completionMap (modPowerQuotientHom G n)).hom.toMonoidHom.comp
        e.symm.toMonoidHom)

theorem modPowerAbelianization_natCard_eq_of_completion_compatibility
    {G H : Type} [Group G] [Group H]
    {n : ℕ} [Finite (ModPowerAbelianization G n)]
    [Finite (ModPowerAbelianization H n)]
    (e : profiniteCompletion G ≃* profiniteCompletion H)
    (hcompatible : ModPowerCompletionCompatibility e n) :
    Nat.card (ModPowerAbelianization G n) =
      Nat.card (ModPowerAbelianization H n) := by
  apply le_antisymm
  · exact modPowerAbelianization_card_le_of_completion_equiv
      e.symm hcompatible.2
  · exact modPowerAbelianization_card_le_of_completion_equiv
      e hcompatible.1

theorem modPowerAbelianization_card_le_of_continuous_completion_equiv
    {G H : Type} [Group G] [Group H]
    {n : ℕ} [Finite (ModPowerAbelianization G n)]
    [Finite (ModPowerAbelianization H n)]
    (e : profiniteCompletion G ≃ₜ* profiniteCompletion H)
    :
    Nat.card (ModPowerAbelianization H n) ≤
      Nat.card (ModPowerAbelianization G n) := by
  let qH : H →* ModPowerAbelianization H n :=
    (QuotientGroup.mk'
      (powMonoidHom n : Abelianization H →* Abelianization H).range).comp
      Abelianization.of
  have hqH : Function.Surjective qH :=
    (QuotientGroup.mk'_surjective _).comp QuotientGroup.mk_surjective
  obtain ⟨r, hr⟩ := transport_finite_surjection e qH hqH
  have hrAb : Function.Surjective (Abelianization.lift r) := by
    intro y
    obtain ⟨x, hx⟩ := hr y
    exact ⟨Abelianization.of x, by
      simpa only [Abelianization.lift_apply_of] using hx⟩
  obtain ⟨rbar, hrbar⟩ :=
    exists_surjective_modPowerAbelianization_lift
      (modPowerAbelianization_pow_eq_one H n)
      (Abelianization.lift r) hrAb
  exact Nat.card_le_card_of_surjective rbar hrbar

theorem modPowerAbelianization_natCard_eq_of_continuous_completion_equiv
    {G H : Type} [Group G] [Group H]
    {n : ℕ} [Finite (ModPowerAbelianization G n)]
    [Finite (ModPowerAbelianization H n)]
    (e : profiniteCompletion G ≃ₜ* profiniteCompletion H)
    :
    Nat.card (ModPowerAbelianization G n) =
      Nat.card (ModPowerAbelianization H n) := by
  apply le_antisymm
  · exact modPowerAbelianization_card_le_of_continuous_completion_equiv
      e.symm
  · exact modPowerAbelianization_card_le_of_continuous_completion_equiv
      e

theorem no_continuous_completion_equiv_cyclicCover_one_degree_ge_three
    {d : ℕ} (hd : 3 ≤ d) :
    ¬ Nonempty
      (profiniteCompletion (CyclicCoverGroup 1) ≃ₜ*
        profiniteCompletion (CyclicCoverGroup d)) := by
  rintro ⟨e⟩
  let n := Nat.card (TorsionQuotient d)
  have hn : n ≠ 0 := by
    have := torsionQuotient_natCard_gt_five hd
    omega
  letI : Finite (TorsionQuotient 1) := torsionQuotient_one_finite
  letI : Finite (TorsionQuotient d) := torsionQuotient_finite hd
  letI : Finite (ModPowerAbelianization (CyclicCoverGroup 1) n) :=
    cyclicCoverModPower_finite 1 hn
  letI : Finite (ModPowerAbelianization (CyclicCoverGroup d) n) :=
    cyclicCoverModPower_finite d hn
  have heq :=
    modPowerAbelianization_natCard_eq_of_continuous_completion_equiv
      (n := n) e
  exact (Nat.ne_of_lt
      (cyclicCover_one_modPower_card_lt_degree_ge_three hd)) heq

theorem no_modPower_completion_compatibility_cyclicCover_one_degree_ge_three
    {d : ℕ} (hd : 3 ≤ d)
    (e : profiniteCompletion (CyclicCoverGroup 1) ≃*
      profiniteCompletion (CyclicCoverGroup d)) :
    ¬ ModPowerCompletionCompatibility e
      (Nat.card (TorsionQuotient d)) := by
  intro hcompatible
  let n := Nat.card (TorsionQuotient d)
  have hn : n ≠ 0 := by
    have := torsionQuotient_natCard_gt_five hd
    omega
  letI : Finite (TorsionQuotient 1) := torsionQuotient_one_finite
  letI : Finite (TorsionQuotient d) := torsionQuotient_finite hd
  letI : Finite (ModPowerAbelianization (CyclicCoverGroup 1) n) :=
    cyclicCoverModPower_finite 1 hn
  letI : Finite (ModPowerAbelianization (CyclicCoverGroup d) n) :=
    cyclicCoverModPower_finite d hn
  have heq :=
    modPowerAbelianization_natCard_eq_of_completion_compatibility
      (n := n) e hcompatible
  exact (Nat.ne_of_lt
      (cyclicCover_one_modPower_card_lt_degree_ge_three hd)) heq

theorem no_cyclicCover_one_degree_ge_three_completion_equiv_of_modPower_continuous
    {d : ℕ} (hd : 3 ≤ d)
    (e : profiniteCompletion (CyclicCoverGroup 1) ≃*
      profiniteCompletion (CyclicCoverGroup d))
    (hcontinuous : Continuous
      ((completionMap
          (modPowerQuotientHom (CyclicCoverGroup d)
            (Nat.card (TorsionQuotient d)))).hom.toMonoidHom.comp
        e.toMonoidHom)) : False := by
  let n := Nat.card (TorsionQuotient d)
  have hn : n ≠ 0 := by
    have := torsionQuotient_natCard_gt_five hd
    omega
  letI : Finite (TorsionQuotient 1) := torsionQuotient_one_finite
  letI : Finite (TorsionQuotient d) := torsionQuotient_finite hd
  letI : Finite (ModPowerAbelianization (CyclicCoverGroup 1) n) :=
    cyclicCoverModPower_finite 1 hn
  letI : Finite (ModPowerAbelianization (CyclicCoverGroup d) n) :=
    cyclicCoverModPower_finite d hn
  have hle :
      Nat.card (ModPowerAbelianization (CyclicCoverGroup d) n) ≤
        Nat.card (ModPowerAbelianization (CyclicCoverGroup 1) n) :=
    modPowerAbelianization_card_le_of_completion_equiv
      (n := n) e hcontinuous
  exact (Nat.not_lt_of_ge hle)
    (cyclicCover_one_modPower_card_lt_degree_ge_three hd)

theorem no_degreeTwo_degreeFour_completion_equiv_of_obstruction_continuous
    (e : profiniteCompletion (CyclicCoverGroup 2) ≃*
      profiniteCompletion (CyclicCoverGroup 4))
    (hcontinuous : Continuous
      ((completionMap degreeFourModThreeHom).hom.toMonoidHom.comp
        e.toMonoidHom)) : False := by
  letI : Finite DegreeTwoObstructionQuotient := by infer_instance
  obtain ⟨r, hr⟩ :=
    transport_finite_surjection_of_continuous_composite e
      degreeFourModThreeHom degreeFourModThreeHom_surjective hcontinuous
  exact not_exists_surjective_degreeTwo_modThreeHom ⟨r, hr⟩

theorem no_continuous_completion_equiv_degreeTwo_degreeFour :
    ¬ Nonempty
      (profiniteCompletion (CyclicCoverGroup 2) ≃ₜ*
        profiniteCompletion (CyclicCoverGroup 4)) := by
  rintro ⟨e⟩
  apply no_degreeTwo_degreeFour_completion_equiv_of_obstruction_continuous
    e.toMulEquiv
  exact (completionMap degreeFourModThreeHom).hom.continuous_toFun.comp
    e.continuous_toFun


end

end Submission.SisterBundleCompletionSeparation
