module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleIndexTwoAbstractContinuity
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleIndexTwoCompletionSeparation

@[expose] public section

/-!
# The square closure in the degree-one sister-bundle completion

The explicit abelianization of the degree-one cyclic cover shows that its
discrete square subgroup is exactly the canonical index-two subgroup.  The
density theorem for kernels of maps on profinite completions then identifies
the *topological closure* of the algebraic square subgroup in the completion
with the kernel of the completed base-mod-two map.

This isolates the remaining strong-completeness input sharply: the desired
openness of the algebraic square subgroup is equivalent to its closedness.
-/

namespace Submission.SisterBundleSquareClosure

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.CompletionReconstruct
open AbsoluteProfiniteRigidity.CompletionSurjection
open Submission.BianchiPresentationContinuity
open Submission.Section7PowerAbelianizationWitness
open Submission.SisterBundleAbelianization
open Submission.SisterBundleCyclicCovers
open Submission.SisterBundleCompletionSeparation
open Submission.SisterBundleCoverEmbedding
open Submission.SisterBundleFiniteIndexCompletion
open Submission.SisterBundleIndexTwoAbstractContinuity
open Submission.SisterBundleMappingTorus
open Submission.SisterBundleModPower
open Submission.StrongCompleteAttempt

noncomputable section

local instance : Finite (TorsionQuotient 1) :=
  torsionQuotient_one_finite

/-- Squaring is surjective on the order-five torsion factor in the
degree-one abelianization. -/
theorem torsionQuotient_one_pow_two_range_eq_top :
    (powMonoidHom 2 : TorsionQuotient 1 →* TorsionQuotient 1).range = ⊤ := by
  rw [MonoidHom.range_eq_top]
  exact (Nat.Coprime.pow_left_bijective (G := TorsionQuotient 1) (by
    rw [torsionQuotient_one_natCard]
    norm_num)).2

/-- Consequently the mod-two abelianization of the degree-one cyclic cover
has exactly two elements: its order-five torsion factor disappears and only
base parity remains. -/
theorem cyclicCover_one_modPower_two_natCard :
    Nat.card (ModPowerAbelianization (CyclicCoverGroup 1) 2) = 2 := by
  have htopCard :
      Nat.card (TorsionQuotient 1 ⧸
        (⊤ : Subgroup (TorsionQuotient 1))) = 1 := by
    let _ : Subsingleton
        (TorsionQuotient 1 ⧸ (⊤ : Subgroup (TorsionQuotient 1))) :=
      QuotientGroup.subsingleton_quotient_top
    exact Nat.card_unique
  calc
    Nat.card (ModPowerAbelianization (CyclicCoverGroup 1) 2) =
        Nat.card
          ((TorsionQuotient 1 ⧸
              (powMonoidHom 2 : TorsionQuotient 1 →*
                TorsionQuotient 1).range) ×
            (Multiplicative ℤ ⧸
              (powMonoidHom 2 : Multiplicative ℤ →*
                Multiplicative ℤ).range)) :=
      Nat.card_congr (cyclicCoverModPowerProductEquiv 1 2).toEquiv
    _ = Nat.card
          (TorsionQuotient 1 ⧸
            (powMonoidHom 2 : TorsionQuotient 1 →*
              TorsionQuotient 1).range) *
        Nat.card
          (Multiplicative ℤ ⧸
            (powMonoidHom 2 : Multiplicative ℤ →*
              Multiplicative ℤ).range) := Nat.card_prod _ _
    _ = 1 * 2 := by
      rw [torsionQuotient_one_pow_two_range_eq_top,
        htopCard, integerPowQuotient_natCard]
    _ = 2 := by norm_num

/-- Finiteness of the mod-two abelianization forces finiteness of the
quotient by the square verbal subgroup. -/
theorem finite_quotient_powerSubgroup_two_of_finite_modPowerAbelianization
    (G : Type) [Group G] [Finite (ModPowerAbelianization G 2)] :
    Finite (G ⧸ powerSubgroup G 2) := by
  let P : Subgroup G := powerSubgroup G 2
  let Q := G ⧸ P
  let q : G →* Q := QuotientGroup.mk' P
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective P
  have hpow : ∀ x : Q, x ^ 2 = 1 := by
    intro x
    exact quotient_powerSubgroup_two_pow_eq_one G x
  let _ : IsMulCommutative Q :=
    isMulCommutativeOfForallSquareEqOne Q hpow
  let _ : CommGroup Q := IsMulCommutative.instCommGroup
  have hqAb : Function.Surjective (Abelianization.lift q) := by
    intro y
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨Abelianization.of x, by simp⟩
  obtain ⟨qbar, hqbar⟩ :=
    exists_surjective_modPowerAbelianization_lift
      hpow (Abelianization.lift q) hqAb
  exact Finite.of_surjective qbar hqbar

/-- For exponent two, quotienting a group by its square verbal subgroup is
the same finite shadow as quotienting its abelianization by squares.  The
surjective comparison gives the required cardinal inequality. -/
theorem quotient_powerSubgroup_two_card_le_modPowerAbelianization
    (G : Type) [Group G] [Finite (ModPowerAbelianization G 2)] :
    Nat.card (G ⧸ powerSubgroup G 2) ≤
      Nat.card (ModPowerAbelianization G 2) := by
  let P : Subgroup G := powerSubgroup G 2
  let Q := G ⧸ P
  let q : G →* Q := QuotientGroup.mk' P
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective P
  have hpow : ∀ x : Q, x ^ 2 = 1 := by
    intro x
    exact quotient_powerSubgroup_two_pow_eq_one G x
  let _ : IsMulCommutative Q :=
    isMulCommutativeOfForallSquareEqOne Q hpow
  let _ : CommGroup Q := IsMulCommutative.instCommGroup
  have hqAb : Function.Surjective (Abelianization.lift q) := by
    intro y
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨Abelianization.of x, by simp⟩
  obtain ⟨qbar, hqbar⟩ :=
    exists_surjective_modPowerAbelianization_lift
      hpow (Abelianization.lift q) hqAb
  let _ : Finite Q := Finite.of_surjective qbar hqbar
  exact Nat.card_le_card_of_surjective qbar hqbar

/-- The square verbal subgroup of the discrete degree-one cyclic cover is
the kernel of base parity, equivalently the range of the degree-two cover. -/
theorem powerSubgroup_two_cyclicCover_one_eq_scale_range :
    powerSubgroup (CyclicCoverGroup 1) 2 =
      (cyclicCoverScaleHom 1 2).range := by
  let P : Subgroup (CyclicCoverGroup 1) :=
    powerSubgroup (CyclicCoverGroup 1) 2
  let K : Subgroup (CyclicCoverGroup 1) :=
    (cyclicCoverBaseModHom 1 2).ker
  have hPK : P ≤ K := by
    dsimp only [P, K]
    rw [Submission.StrongCompleteAttempt.powerSubgroup,
      Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    change cyclicCoverBaseModHom 1 2 (x ^ 2) = 1
    rw [map_pow]
    apply Multiplicative.toAdd.injective
    change 2 • (cyclicCoverBaseModHom 1 2 x).toAdd = 0
    exact ZModModule.char_nsmul_eq_zero 2 _
  let _ : Finite (ModPowerAbelianization (CyclicCoverGroup 1) 2) :=
    cyclicCoverModPower_finite 1 (by norm_num)
  have hPindexLe : P.index ≤ 2 := by
    calc
      P.index = Nat.card ((CyclicCoverGroup 1) ⧸ P) :=
        P.index_eq_card
      _ ≤ Nat.card (ModPowerAbelianization (CyclicCoverGroup 1) 2) :=
        quotient_powerSubgroup_two_card_le_modPowerAbelianization
          (CyclicCoverGroup 1)
      _ = 2 := cyclicCover_one_modPower_two_natCard
  let _ : Finite ((CyclicCoverGroup 1) ⧸ P) :=
    finite_quotient_powerSubgroup_two_of_finite_modPowerAbelianization
      (CyclicCoverGroup 1)
  let _ : P.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hKindex : K.index = 2 := by
    dsimp only [K]
    rw [Subgroup.index_ker]
    have hrange : (cyclicCoverBaseModHom 1 2).range = ⊤ :=
      MonoidHom.range_eq_top.mpr (cyclicCoverBaseModHom_surjective 1 2)
    rw [hrange]
    calc
      Nat.card (↑(⊤ : Subgroup (Multiplicative (ZMod 2)))) =
          Nat.card (Multiplicative (ZMod 2)) :=
        Nat.card_congr Subgroup.topEquiv.toEquiv
      _ = Nat.card (ZMod 2) := Nat.card_congr Multiplicative.toAdd
      _ = 2 := Nat.card_zmod 2
  have hPindexGe : 2 ≤ P.index := by
    calc
      2 = K.index := hKindex.symm
      _ ≤ P.index := Nat.le_of_dvd
        (Nat.pos_of_ne_zero
          (Subgroup.FiniteIndex.index_ne_zero (H := P)))
        (Subgroup.index_dvd_of_le hPK)
  have hPindex : P.index = 2 := Nat.le_antisymm hPindexLe hPindexGe
  have hPKeq : P = K := by
    apply le_antisymm hPK
    by_contra hnot
    have hne : P ≠ K := by
      intro h
      apply hnot
      rw [h]
    have hstrict : P < K := lt_of_le_of_ne hPK hne
    have hindexStrict := Subgroup.index_strictAnti hstrict
    rw [hPindex, hKindex] at hindexStrict
    exact (Nat.lt_irrefl 2) hindexStrict
  calc
    powerSubgroup (CyclicCoverGroup 1) 2 = K := hPKeq
    _ = (cyclicCoverScaleHom 1 2).range :=
      (cyclicCoverScaleHom_range 1 2).symm

/-- Every element of the completion of the two-element multiplicative group
has square one. -/
theorem profiniteCompletion_zmod_two_pow_eq_one
    (x : profiniteCompletion (Multiplicative (ZMod 2))) :
    x ^ 2 = 1 := by
  let e := finiteMulEquivCompletion (Multiplicative (ZMod 2))
  obtain ⟨a, rfl⟩ := e.surjective x
  have ha : a ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    change 2 • a.toAdd = 0
    exact ZModModule.char_nsmul_eq_zero 2 _
  calc
    (e a) ^ 2 = e (a ^ 2) := (map_pow e a 2).symm
    _ = e 1 := congrArg e ha
    _ = 1 := e.map_one

/-- In the degree-one completion, the closure of the algebraic square
subgroup is exactly the kernel of the completed base-parity quotient. -/
theorem topologicalClosure_powerSubgroup_two_completion_cyclicCover_one :
    (powerSubgroup
        (profiniteCompletion (CyclicCoverGroup 1)) 2).topologicalClosure =
      (completionMap (cyclicCoverBaseModHom 1 2)).hom.ker := by
  let G := CyclicCoverGroup 1
  let Q := Multiplicative (ZMod 2)
  let q : G →* Q := cyclicCoverBaseModHom 1 2
  let C : Subgroup (profiniteCompletion G) :=
    (powerSubgroup (profiniteCompletion G) 2).topologicalClosure
  let K : Subgroup (profiniteCompletion G) := (completionMap q).hom.ker
  change C = K
  apply le_antisymm
  · apply Subgroup.topologicalClosure_minimal
      (powerSubgroup (profiniteCompletion G) 2)
      ?_ (isClosed_singleton.preimage
        (completionMap q).hom.continuous_toFun)
    rw [Submission.StrongCompleteAttempt.powerSubgroup,
      Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    change completionMap q (x ^ 2) = 1
    rw [map_pow, profiniteCompletion_zmod_two_pow_eq_one]
  · intro x hx
    let xK : K := ⟨x, hx⟩
    have hclosed : IsClosed
        ((Subtype.val : K → profiniteCompletion G) ⁻¹' (C : Set _)) :=
      (Subgroup.isClosed_topologicalClosure
        (powerSubgroup (profiniteCompletion G) 2)).preimage
          continuous_subtype_val
    have hdense : DenseRange (completionMapKernelEta q) :=
      completionMapKernelEta_denseRange q
    have hall : ∀ y : K, (y : profiniteCompletion G) ∈ C := by
      apply isClosed_property hdense hclosed
      intro g
      have hgpow : (g : G) ∈ powerSubgroup G 2 := by
        rw [powerSubgroup_two_cyclicCover_one_eq_scale_range,
          cyclicCoverScaleHom_range]
        exact g.property
      apply Subgroup.le_topologicalClosure
        (powerSubgroup (profiniteCompletion G) 2)
      let eta' : G →* profiniteCompletion G :=
        (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
      have hmap : eta' g ∈
          Subgroup.map eta' (powerSubgroup G 2) :=
        ⟨g, hgpow, rfl⟩
      have hetaPow : eta' g ∈
          powerSubgroup (profiniteCompletion G) 2 :=
        map_powerSubgroup_le_for_powerWidth eta' 2 hmap
      rw [completionMapKernelEta_apply]
      exact hetaPow
    exact hall xK

/-- The closure just identified is open. -/
theorem isOpen_topologicalClosure_powerSubgroup_two_completion_cyclicCover_one :
    IsOpen
      ((powerSubgroup
        (profiniteCompletion (CyclicCoverGroup 1)) 2).topologicalClosure :
          Set (profiniteCompletion (CyclicCoverGroup 1))) := by
  rw [topologicalClosure_powerSubgroup_two_completion_cyclicCover_one]
  let eQ := finiteMulEquivCompletion (Multiplicative (ZMod 2))
  let _ : Finite (profiniteCompletion (Multiplicative (ZMod 2))) :=
    Finite.of_injective eQ.symm eQ.symm.injective
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (isClosed_singleton.preimage
      (completionMap (cyclicCoverBaseModHom 1 2)).hom.continuous_toFun)

/-- Thus, for this exact completion, openness of the square subgroup is
equivalent to the sole residual issue of algebraic closedness. -/
theorem isOpen_powerSubgroup_two_completion_cyclicCover_one_iff_isClosed :
    IsOpen
        (powerSubgroup
          (profiniteCompletion (CyclicCoverGroup 1)) 2 :
            Set (profiniteCompletion (CyclicCoverGroup 1))) ↔
      IsClosed
        (powerSubgroup
          (profiniteCompletion (CyclicCoverGroup 1)) 2 :
            Set (profiniteCompletion (CyclicCoverGroup 1))) := by
  constructor
  · exact Subgroup.isClosed_of_isOpen _
  · intro hclosed
    have heq :
        (powerSubgroup
          (profiniteCompletion (CyclicCoverGroup 1)) 2).topologicalClosure =
        powerSubgroup
          (profiniteCompletion (CyclicCoverGroup 1)) 2 := by
      apply SetLike.coe_injective
      rw [Subgroup.topologicalClosure_coe]
      exact hclosed.closure_eq
    rw [← heq]
    exact
      isOpen_topologicalClosure_powerSubgroup_two_completion_cyclicCover_one

/-- Closedness, openness, and finite index are equivalent for this square
subgroup.  The finite-index-to-open direction is the already formalized
Baire power-word argument; the converse is compactness. -/
theorem finiteIndex_powerSubgroup_two_completion_cyclicCover_one_iff_isClosed :
    (powerSubgroup
        (profiniteCompletion (CyclicCoverGroup 1)) 2).FiniteIndex ↔
      IsClosed
        (powerSubgroup
          (profiniteCompletion (CyclicCoverGroup 1)) 2 :
            Set (profiniteCompletion (CyclicCoverGroup 1))) := by
  constructor
  · intro hindex
    exact Subgroup.isClosed_of_isOpen _
      (isOpen_powerSubgroup_of_finiteIndex_baire
        (ProfiniteGrp.ProfiniteCompletion.completion
          (.mk (CyclicCoverGroup 1))) 2 hindex)
  · intro hclosed
    have hopen : IsOpen
        (powerSubgroup
          (profiniteCompletion (CyclicCoverGroup 1)) 2 :
            Set (profiniteCompletion (CyclicCoverGroup 1))) :=
      isOpen_powerSubgroup_two_completion_cyclicCover_one_iff_isClosed.2
        hclosed
    exact Subgroup.finiteIndex_iff_finite_quotient.2
      (Subgroup.quotient_finite_of_isOpen _ hopen)

/-- The completed base-parity kernel has index exactly two. -/
theorem completion_cyclicCover_one_baseModTwo_ker_index :
    (completionMap (cyclicCoverBaseModHom 1 2)).hom.ker.index = 2 := by
  rw [Subgroup.index_ker]
  have hrange :
      (completionMap (cyclicCoverBaseModHom 1 2)).hom.range = ⊤ :=
    MonoidHom.range_eq_top.mpr
      (completionMap_surjective (cyclicCoverBaseModHom 1 2)
        (cyclicCoverBaseModHom_surjective 1 2))
  rw [hrange]
  calc
    Nat.card
        (↑(⊤ : Subgroup
          (profiniteCompletion (Multiplicative (ZMod 2))))) =
        Nat.card (profiniteCompletion (Multiplicative (ZMod 2))) :=
      Nat.card_congr Subgroup.topEquiv.toEquiv
    _ = Nat.card (Multiplicative (ZMod 2)) :=
      (Nat.card_congr
        (finiteMulEquivCompletion (Multiplicative (ZMod 2))).toEquiv).symm
    _ = Nat.card (ZMod 2) := Nat.card_congr Multiplicative.toAdd
    _ = 2 := Nat.card_zmod 2

/-- Whenever the residual closedness condition holds, the algebraic square
subgroup itself is the canonical completed parity kernel and has index two. -/
theorem powerSubgroup_two_completion_cyclicCover_one_index_eq_two_of_isClosed
    (hclosed : IsClosed
      (powerSubgroup
        (profiniteCompletion (CyclicCoverGroup 1)) 2 :
          Set (profiniteCompletion (CyclicCoverGroup 1)))) :
    (powerSubgroup
      (profiniteCompletion (CyclicCoverGroup 1)) 2).index = 2 := by
  have heq :
      (powerSubgroup
        (profiniteCompletion (CyclicCoverGroup 1)) 2).topologicalClosure =
      powerSubgroup
        (profiniteCompletion (CyclicCoverGroup 1)) 2 := by
    apply SetLike.coe_injective
    rw [Subgroup.topologicalClosure_coe]
    exact hclosed.closure_eq
  calc
    (powerSubgroup
        (profiniteCompletion (CyclicCoverGroup 1)) 2).index =
        (powerSubgroup
          (profiniteCompletion (CyclicCoverGroup 1)) 2).topologicalClosure.index :=
      congrArg Subgroup.index heq.symm
    _ = (completionMap (cyclicCoverBaseModHom 1 2)).hom.ker.index :=
      congrArg Subgroup.index
        topologicalClosure_powerSubgroup_two_completion_cyclicCover_one
    _ = 2 := completion_cyclicCover_one_baseModTwo_ker_index

/-- A noncontinuous two-element quotient can only survive on the open
closure while vanishing on its dense algebraic square subgroup. -/
def DenseInvisibleSquareQuotient
    (f : profiniteCompletion (CyclicCoverGroup 1) →*
      profiniteCompletion (Multiplicative (ZMod 2))) : Prop :=
  let C :=
    (powerSubgroup
      (profiniteCompletion (CyclicCoverGroup 1)) 2).topologicalClosure
  IsOpen (C : Set (profiniteCompletion (CyclicCoverGroup 1))) ∧
    Function.Surjective (f.domRestrict C) ∧
    Dense
      ((Subtype.val : C → profiniteCompletion (CyclicCoverGroup 1)) ⁻¹'
        (powerSubgroup
          (profiniteCompletion (CyclicCoverGroup 1)) 2 : Set _)) ∧
    ∀ x : C,
      (x : profiniteCompletion (CyclicCoverGroup 1)) ∈
          powerSubgroup
            (profiniteCompletion (CyclicCoverGroup 1)) 2 →
        f x = 1

/-- Every surjection from the degree-one completion to the completed
two-element group is either continuous or exhibits the preceding explicit
dense-invisible pathology. -/
theorem continuous_or_denseInvisibleSquareQuotient
    (f : profiniteCompletion (CyclicCoverGroup 1) →*
      profiniteCompletion (Multiplicative (ZMod 2)))
    (_hf : Function.Surjective f) :
    Continuous f ∨ DenseInvisibleSquareQuotient f := by
  let C : Subgroup (profiniteCompletion (CyclicCoverGroup 1)) :=
    (powerSubgroup
      (profiniteCompletion (CyclicCoverGroup 1)) 2).topologicalClosure
  have hcard :
      Nat.card (profiniteCompletion (Multiplicative (ZMod 2))) = 2 := by
    calc
      Nat.card (profiniteCompletion (Multiplicative (ZMod 2))) =
          Nat.card (Multiplicative (ZMod 2)) :=
        (Nat.card_congr
          (finiteMulEquivCompletion (Multiplicative (ZMod 2))).toEquiv).symm
      _ = Nat.card (ZMod 2) := Nat.card_congr Multiplicative.toAdd
      _ = 2 := Nat.card_zmod 2
  let eQ := finiteMulEquivCompletion (Multiplicative (ZMod 2))
  let _ : Finite (profiniteCompletion (Multiplicative (ZMod 2))) :=
    Finite.of_injective eQ.symm eQ.symm.injective
  let _ : Fact
      (Nat.Prime (Nat.card
        (profiniteCompletion (Multiplicative (ZMod 2))))) :=
    ⟨by rw [hcard]; norm_num⟩
  rcases Subgroup.eq_bot_or_eq_top_of_prime_card
      (Subgroup.map f C) with himage | himage
  · left
    have hCle : C ≤ f.ker := by
      intro x hx
      have hfx : f x ∈ Subgroup.map f C := ⟨x, hx, rfl⟩
      rw [himage] at hfx
      exact hfx
    have hopenKer : IsOpen
        (f.ker : Set (profiniteCompletion (CyclicCoverGroup 1))) :=
      Subgroup.isOpen_mono hCle
        isOpen_topologicalClosure_powerSubgroup_two_completion_cyclicCover_one
    exact (finiteImagePairCoveredByEta_iff_continuous f).1
      ((finiteImagePairCoveredByEta_iff_isOpen_ker f).2 hopenKer)
  · right
    change IsOpen C.carrier ∧
      Function.Surjective (f.domRestrict C) ∧
      Dense
        ((Subtype.val : C →
          profiniteCompletion (CyclicCoverGroup 1)) ⁻¹'
            (powerSubgroup
              (profiniteCompletion (CyclicCoverGroup 1)) 2 : Set _)) ∧
      ∀ x : C,
        (x : profiniteCompletion (CyclicCoverGroup 1)) ∈
            powerSubgroup
              (profiniteCompletion (CyclicCoverGroup 1)) 2 →
          f x = 1
    refine ⟨
      isOpen_topologicalClosure_powerSubgroup_two_completion_cyclicCover_one,
      ?_, ?_, ?_⟩
    · intro y
      have hy : y ∈ Subgroup.map f C := by
        rw [himage]
        exact Subgroup.mem_top y
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨⟨x, hx⟩, hxy⟩
    · rw [Subtype.dense_iff]
      intro x hx
      have hx' : x ∈ closure
          (powerSubgroup
            (profiniteCompletion (CyclicCoverGroup 1)) 2 : Set _) := by
        rw [← Subgroup.topologicalClosure_coe]
        exact hx
      apply closure_mono
          (s := (powerSubgroup
            (profiniteCompletion (CyclicCoverGroup 1)) 2 : Set _)) ?_ hx'
      intro y hy
      refine ⟨⟨y, Subgroup.le_topologicalClosure
        (powerSubgroup
          (profiniteCompletion (CyclicCoverGroup 1)) 2) hy⟩, ?_, rfl⟩
      exact hy
    · intro x hx
      rw [← MonoidHom.mem_ker]
      exact powerSubgroup_natCard_le_ker f (by
        rw [hcard]
        exact hx)

/-- Specialization of the dichotomy to the canonical parity quotient
transported through an arbitrary abstract completion equivalence. -/
theorem transported_degreeTwo_parity_continuous_or_denseInvisible
    (e : profiniteCompletion (CyclicCoverGroup 1) ≃*
      profiniteCompletion (CyclicCoverGroup 2)) :
    let f :=
      (completionMap (cyclicCoverBaseModHom 2 2)).hom.toMonoidHom.comp
        e.toMonoidHom
    Continuous f ∨ DenseInvisibleSquareQuotient f := by
  let f :=
    (completionMap (cyclicCoverBaseModHom 2 2)).hom.toMonoidHom.comp
      e.toMonoidHom
  apply continuous_or_denseInvisibleSquareQuotient f
  exact
    (completionMap_surjective (cyclicCoverBaseModHom 2 2)
      (cyclicCoverBaseModHom_surjective 2 2)).comp e.surjective

/-- Algebraic closedness of the degree-one square subgroup rules out the
dense-invisible branch for every transported parity quotient. -/
theorem continuous_transport_degreeTwo_parity_of_closed_squareSubgroup
    (e : profiniteCompletion (CyclicCoverGroup 1) ≃*
      profiniteCompletion (CyclicCoverGroup 2))
    (hclosed : IsClosed
      (powerSubgroup
        (profiniteCompletion (CyclicCoverGroup 1)) 2 :
          Set (profiniteCompletion (CyclicCoverGroup 1)))) :
    Continuous
      ((completionMap (cyclicCoverBaseModHom 2 2)).hom.toMonoidHom.comp
        e.toMonoidHom) := by
  apply
    continuous_transport_degreeTwo_indexTwoQuotient_of_finiteIndex_squareSubgroup
      e
  exact
    finiteIndex_powerSubgroup_two_completion_cyclicCover_one_iff_isClosed.2
      hclosed

/-- The degree-one/degree-two obstruction is invariant under changing the
discrete models on either side.  This is the convenient form when the two
groups arise as intersections inside larger groups. -/
theorem no_topological_completion_equiv_of_degreeOne_degreeTwo_models
    {G H : Type} [Group G] [Group H]
    (eG : G ≃* CyclicCoverGroup 1)
    (eH : H ≃* CyclicCoverGroup 2) :
    ¬ Nonempty (profiniteCompletion G ≃ₜ* profiniteCompletion H) := by
  rintro ⟨E⟩
  apply
    Submission.SisterBundleIndexTwoCompletionSeparation.no_continuous_completion_equiv_degreeOne_degreeTwo
  exact ⟨
    (Submission.SisterBundleIndexTwoCompletionSeparation.completionContinuousMulEquivOfMulEquiv
        eG).symm.trans
      (E.trans
        (Submission.SisterBundleIndexTwoCompletionSeparation.completionContinuousMulEquivOfMulEquiv
          eH))⟩

/-- If an ambient topological completion equivalence identifies two open
subgroups modeled respectively on the degree-one and degree-two cyclic-cover
completions, it contradicts the explicit sister-bundle separation theorem. -/
theorem false_of_maps_degreeOne_degreeTwo_completion_models
    {G H : Type} [Group G] [Group H]
    (E : profiniteCompletion G ≃ₜ* profiniteCompletion H)
    (U : Subgroup (profiniteCompletion G))
    (V : Subgroup (profiniteCompletion H))
    (hUOpen : IsOpen (U : Set (profiniteCompletion G)))
    (EU : profiniteCompletion (CyclicCoverGroup 1) ≃ₜ* U)
    (EV : profiniteCompletion (CyclicCoverGroup 2) ≃ₜ* V)
    (hmap : Subgroup.map E.toMonoidHom U = V) : False := by
  let R₀ : U ≃ₜ* Subgroup.map E.toMonoidHom U :=
    Submission.SisterBundleIndexTwoCompletionSeparation.completionContinuousMulEquivSubgroupMap
      E U hUOpen
  let R : U ≃ₜ* V := by
    rw [← hmap]
    exact R₀
  apply
    Submission.SisterBundleIndexTwoCompletionSeparation.no_continuous_completion_equiv_degreeOne_degreeTwo
  exact ⟨EU.trans (R.trans EV.symm)⟩

/-- Intersection-shaped specialization used by finite-index subgroup
correspondence: an equivalence cannot carry an open intersection with the
degree-one completion model to one with the degree-two model. -/
theorem false_of_maps_intersection_degreeOne_degreeTwo_completion_models
    {G H : Type} [Group G] [Group H]
    (E : profiniteCompletion G ≃ₜ* profiniteCompletion H)
    (A B : Subgroup (profiniteCompletion G))
    (C D : Subgroup (profiniteCompletion H))
    (hABOpen : IsOpen ((A ⊓ B : Subgroup (profiniteCompletion G)) :
      Set (profiniteCompletion G)))
    (EAB : profiniteCompletion (CyclicCoverGroup 1) ≃ₜ* ↑(A ⊓ B))
    (ECD : profiniteCompletion (CyclicCoverGroup 2) ≃ₜ* ↑(C ⊓ D))
    (hmap : Subgroup.map E.toMonoidHom (A ⊓ B) = C ⊓ D) : False := by
  exact false_of_maps_degreeOne_degreeTwo_completion_models
    E (A ⊓ B) (C ⊓ D) hABOpen EAB ECD hmap

end

end Submission.SisterBundleSquareClosure
