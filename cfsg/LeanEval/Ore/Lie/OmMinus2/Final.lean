module

public import LeanEval.Ore.Lie.OmMinus2.Transport
public import LeanEval.Ore.Lie.OmMinus2.Dickson
public import CFSG.ClassicalGroups.Orthogonal.Matrix

/-!
# The `StatedProj` statement for `|K| = 2` from the `ZMod 2` orthogonal-group statement
-/

public section

namespace CFSG.LeanEval.Ore.OmM2

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

open CFSG.Open Matrix CFSG.ClassicalGroups.Orthogonal
open scoped commutatorElement

/-- `Ω` over `ZMod 2` is `[O, O]` (as linear equivalences). -/
noncomputable def omegaEquiv (m : ℕ) :
    StatedOmega (Q2 m) ≃* (⁅Orth m, Orth m⁆ : Subgroup (V m ≃ₗ[ZMod 2] V m)) :=
  ((toLinEquiv (Idx m) (ZMod 2)).subgroupMap (StatedOmega (Q2 m))).trans
    (MulEquiv.subgroupCongr (by
      rw [statedOmega_eq_comap (qs2_coe m)]
      exact Subgroup.map_comap_eq_self_of_surjective (toLinEquiv (Idx m) (ZMod 2)).surjective _))

/-- Transfer from the `𝔽₂` model: if every element of `[Orth m, Orth m]` is a commutator, then so is every element of `Ω` of the minus-type quadratic form in dimension `2(m+1)` over any field with two elements. -/
theorem ore_statedOmega_of_orth (m : ℕ)
    (h : commutatorSet (⁅Orth m, Orth m⁆ : Subgroup (V m ≃ₗ[ZMod 2] V m)) = Set.univ)
    (K : Type) [Field K] [Finite K] (hK : Nat.card K = 2) (b c : K)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    commutatorSet (StatedOmega (StatedQuadMinus (m + 1) K b c)) = Set.univ := by
  haveI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card]; exact hK
  let φ : K ≃+* ZMod 2 := (ZMod.ringEquivOfPrime K Nat.prime_two hcard).symm
  have hc : φ c = 1 := by
    have h0 := hbc 0
    simp only [ne_eq, zero_pow two_ne_zero, mul_zero, zero_add] at h0
    have : φ c ≠ 0 := fun hh => h0 (φ.injective (by rw [hh, map_zero]))
    have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact key _ this
  have hb : φ b = 1 := by
    have h1 := hbc 1
    have : φ (1 ^ 2 + b * 1 + c) ≠ 0 := fun hh => h1 (φ.injective (by rw [hh, map_zero]))
    simp only [map_add, map_mul, map_pow, map_one, hc] at this
    have key : ∀ x : ZMod 2, (1 : ZMod 2) ^ 2 + x * 1 + 1 ≠ 0 → x = 1 := by decide
    exact key _ this
  have hQ : ∀ v : Fin (m + 1 - 1) ⊕ Fin (m + 1 - 1) ⊕ Fin 2 → K,
      Q2 m (fun i => φ (v i)) = φ (StatedQuadMinus (m + 1) K b c v) := by
    intro v
    show CFSG.MatrixModel.minusQuadCore m (ZMod 2) 1 1 (fun i => φ (v i)) =
      φ (CFSG.MatrixModel.minusQuadCore (m + 1 - 1) K b c v)
    simp [CFSG.MatrixModel.minusQuadCore, map_sum, map_add, map_mul, map_pow, hb, hc]
  have e1 : StatedOmega (StatedQuadMinus (m + 1) K b c) ≃* StatedOmega (Q2 m) :=
    ((glMap φ).subgroupMap (StatedOmega (StatedQuadMinus (m + 1) K b c))).trans
      (MulEquiv.subgroupCongr (map_StatedOmega φ _ _ hQ))
  exact commutatorSet_eq_univ_of_mulEquiv (e1.trans (omegaEquiv m)) h

/-- Projective version of `ore_statedOmega_of_orth`: Ore's conjecture for `PΩ⁻_{2(m+1)}(2)` follows from the statement for `[Orth m, Orth m]`. -/
theorem ore_statedProj_of_orth (m : ℕ)
    (h : commutatorSet (⁅Orth m, Orth m⁆ : Subgroup (V m ≃ₗ[ZMod 2] V m)) = Set.univ)
    (K : Type) [Field K] [Finite K] (hK : Nat.card K = 2) (b c : K)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    commutatorSet (StatedProj (StatedOmega (StatedQuadMinus (m + 1) K b c))) = Set.univ :=
  commutatorSet_eq_univ_of_surjective (QuotientGroup.mk' _) QuotientGroup.mk_surjective
    (ore_statedOmega_of_orth m h K hK b c hbc)

/-- Elementwise form (what `CommModScalar` needs, with `z = 1`). -/
theorem exists_comm_of_orth (m : ℕ)
    (h : commutatorSet (⁅Orth m, Orth m⁆ : Subgroup (V m ≃ₗ[ZMod 2] V m)) = Set.univ)
    (K : Type) [Field K] [Finite K] (hK : Nat.card K = 2) (b c : K)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (g : GL (Idx m) K) (hg : g ∈ StatedOmega (CFSG.MatrixModel.minusQuadCore m K b c)) :
    ∃ x ∈ StatedOmega (CFSG.MatrixModel.minusQuadCore m K b c),
      ∃ y ∈ StatedOmega (CFSG.MatrixModel.minusQuadCore m K b c), x * y * x⁻¹ * y⁻¹ = g := by
  have hu := ore_statedOmega_of_orth m h K hK b c hbc
  have : (⟨g, hg⟩ : StatedOmega (StatedQuadMinus (m + 1) K b c)) ∈ commutatorSet _ := by
    rw [hu]; trivial
  obtain ⟨x, y, hxy⟩ := this
  exact ⟨x.1, x.2, y.1, y.2, congrArg Subtype.val hxy⟩

end CFSG.LeanEval.Ore.OmM2
