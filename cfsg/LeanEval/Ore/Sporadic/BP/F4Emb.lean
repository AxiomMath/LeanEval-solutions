module

public import CFSG.LieType.Chevalley.C2E6NativeF4Building
public import CFSG.HardMathSupport.Lang.AnisoE6.F4GraphFixed
public import CFSG.LieType.Chevalley.AmbientTwistedFrobeniusFixedNormalizer
public import CFSG.LieType.Chevalley.SingleEdgePerfect
public import CFSG.LocalAnalysis.StandardType.GGTableBExcSmallRanksTri

/-!
# `F₄(2)` embeds in `²E₆(2)`

`adjointGroup Tag.F4 (ZMod 2) ↪ stdGroup`: base change of `F₄(2) ≃ twistedFixedGroup E₆ 𝔽₂ id` to an
algebraic closure `L`, where the image lies in `T_L = twistedFixedGroup E₆ L Fr`; `F₄(2)` is perfect so
the image lies in `[T_L, T_L] = (graphFixedRootGroup E₆ 𝔽₄ bar)` mapped by base change.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BP

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.C2E6Std
  CFSG.LieType.Chevalley.C2E6Overlap CFSG.HardMathSupport.Lang.AnisoE6

theorem exists_injective_F4_stdGroup :
    ∃ f : ↥(adjointGroup Tag.F4 (ZMod 2)) →* ↥stdGroup, Function.Injective f := by
  classical
  haveI : CharP (AlgebraicClosure K) 2 :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective 2
  set L := AlgebraicClosure K with hL
  obtain ⟨Fr, hFr⟩ : ∃ Fr : L →+* L, ∀ c, Fr c = c ^ 2 ^ 1 :=
    ⟨iterateFrobenius L 2 1, fun c => by rw [iterateFrobenius_def]⟩
  have hK : Nat.card K = (2 ^ 1) ^ TwistTag.E6.order := by
    rw [Nat.card_eq_fintype_card, card_K]; rfl
  have hσ : ∀ c, barHom c = c ^ 2 ^ 1 := fun c => by simp [barHom_apply, bar]
  have hnorm := (exceptional_ambient_twisted_Frobenius_fixed_normalizer (p := 2) (f := 1)
    TwistTag.E6 Nat.prime_two (by norm_num) K hK barHom hσ L Fr hFr).2.2.2.2.1
  set j := baseChangeGL (τ := TwistTag.E6.tag) (algebraMap K L) with hj
  have hjinj : Function.Injective j := baseChangeGL_injective _
  -- the prime field embedding
  set f0 : ZMod 2 →+* L := ZMod.castHom (dvd_refl 2) L with hf0
  set ι := baseChangeGL (τ := TwistTag.E6.tag) f0 with hι
  have hιinj : Function.Injective ι := baseChangeGL_injective _
  have hfix : ∀ c : ZMod 2, f0 ((RingHom.id (ZMod 2)) c) = Fr (f0 c) := by
    intro c
    rw [hFr]
    simp only [RingHom.id_apply, pow_one]
    have : c ^ 2 = c := ZMod.pow_card c
    rw [← map_pow, this]
  -- the homomorphism F4(2) → ModGL E6 L
  let e := e6FixedF4EquivAll (ZMod 2)
  let ι' : ↥(adjointGroup Tag.F4 (ZMod 2)) →* ModGL TwistTag.E6.tag L :=
    ι.comp ((twistedFixedGroup TwistTag.E6 (ZMod 2) (RingHom.id (ZMod 2))).subtype.comp
      e.symm.toMonoidHom)
  have hι'inj : Function.Injective ι' := fun a b h =>
    e.symm.injective (Subtype.ext (hιinj h))
  have hrangeT : ι'.range ≤ twistedFixedGroup TwistTag.E6 L Fr := by
    rintro _ ⟨x, rfl⟩
    exact CFSG.StandardType.TableBExcSmallRanks.baseChangeGL_mem_twistedFixedGroup
      TwistTag.E6 f0 (RingHom.id (ZMod 2)) Fr hfix (e.symm x).2
  have hperf : (⊤ : Subgroup ↥(adjointGroup Tag.F4 (ZMod 2))) =
      ⁅(⊤ : Subgroup ↥(adjointGroup Tag.F4 (ZMod 2))), ⊤⁆ := by
    rw [← commutator_def]
    exact (single_edge_perfect Tag.F4 (ZMod 2) (Or.inl rfl)).symm
  have hrange : ι'.range ≤
      ⁅twistedFixedGroup TwistTag.E6 L Fr, twistedFixedGroup TwistTag.E6 L Fr⁆ := by
    rw [MonoidHom.range_eq_map, hperf, Subgroup.map_commutator, ← MonoidHom.range_eq_map]
    exact Subgroup.commutator_mono hrangeT hrangeT
  rw [hnorm] at hrange
  -- lift into stdGroup
  let ψ : ↥(adjointGroup Tag.F4 (ZMod 2)) →*
      ↥((graphFixedRootGroup TwistTag.E6 K barHom).map j) := ι'.codRestrict _ (fun x => hrange ⟨x, rfl⟩)
  let eq := (graphFixedRootGroup TwistTag.E6 K barHom).equivMapOfInjective j hjinj
  refine ⟨eq.symm.toMonoidHom.comp ψ, ?_⟩
  intro a b h
  apply hι'inj
  have := eq.symm.injective h
  exact congrArg Subtype.val this

end CFSG.LeanEval.Ore.BP
