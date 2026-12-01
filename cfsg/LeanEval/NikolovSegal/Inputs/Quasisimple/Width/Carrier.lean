module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Generic
public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.PSL
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.BridgeA
public import CFSG.HardMathSupport.Dickson.DefCharOuter.Export.LinearA

/-!
# Width of the type-`A` carriers (node `qs-wtr`)

* `PSL_n(F)`, `n ≥ 3`, has commutator width `≤ 16` (image of `SL_n(F)`, `sl_isCommProd_sixteen`);
* every type-`A` catalogue carrier `d.Group` of rank `≥ 2` has width `≤ 16`;
* rank one: `PSL_2(q)` is finite perfect of order `≤ q⁴`, so width `≤ K⁴` for `q ≤ K`.
-/

public section

namespace NikolovSegal.Quasisimple.Width

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag TauCeti

theorem commWidthLE_projectiveSL {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    CommWidthLE (projectiveSL n K) 16 := by
  intro g
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  exact (sl_isCommProd_sixteen hn A).map (proj n K)

theorem commWidthLE_statedProj_SL {K : Type} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    CommWidthLE (CFSG.Open.StatedProj (CFSG.Open.StatedSL n K)) 16 :=
  CommWidthLE.of_mulEquiv (CFSG.CGT.Timmesfeld75.projectiveSLMulEquivStatedProj n K)
    (commWidthLE_projectiveSL hn)

/-- Type `A`, rank `≥ 2`: width `≤ 16`, uniformly in the field. -/
theorem commWidthLE_typeA_of_two_le (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower)
    (hd : d.1 = .A r q) (hr : 2 ≤ r) : CommWidthLE d.Group 16 := by
  obtain ⟨K, _, _, hn, -, ⟨e⟩⟩ := LargeField.bridgeA d r q hd hr
  exact CommWidthLE.of_mulEquiv e.symm (commWidthLE_projectiveSL hn)

theorem natCard_projectiveSL_two_le {K : Type*} [Field K] [Finite K] :
    Nat.card (projectiveSL 2 K) ≤ Nat.card K ^ 4 := by
  have h1 : Nat.card (projectiveSL 2 K) ≤ Nat.card (Matrix.SpecialLinearGroup (Fin 2) K) :=
    Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective (s := scalars 2 K))
  have h2 : Nat.card (Matrix.SpecialLinearGroup (Fin 2) K) ≤ Nat.card (Matrix (Fin 2) (Fin 2) K) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have h3 : Nat.card (Matrix (Fin 2) (Fin 2) K) = Nat.card K ^ 4 := by
    haveI := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card]
    show Fintype.card (Fin 2 → Fin 2 → K) = _
    simp [Fintype.card_fun, Nat.card_eq_fintype_card]
    ring
  omega

/-- A simple group with two non-commuting elements is perfect. -/
theorem commutator_eq_top_of_isSimpleGroup_of_noncomm {G : Type*} [Group G] (_ : IsSimpleGroup G)
    (a b : G) (hab : a * b ≠ b * a) : commutator G = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) with h | h
  · exfalso
    apply hab
    have hm : a * b * a⁻¹ * b⁻¹ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h, Subgroup.mem_bot] at hm
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hm)
  · exact h

/-- Type `A`, rank `1`: finite perfect of order `≤ q⁴`. -/
theorem commWidthLE_typeA_rank_one (d : ValidLieTypeIndex) (q : PrimePower)
    (hd : d.1 = .A 1 q) : CommWidthLE d.Group (d.fieldOrder ^ 4) := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  obtain ⟨hfin, hsimp, a, b, hab⟩ : Finite (ValidLieTypeIndex.Group ⟨.A 1 q, hv⟩) ∧
      IsSimpleGroup (ValidLieTypeIndex.Group ⟨.A 1 q, hv⟩) ∧
      ∃ a b : ValidLieTypeIndex.Group ⟨.A 1 q, hv⟩, a * b ≠ b * a :=
    CFSG.HardMathSupport.Dickson.DefCharOuter.Export.carrier_A 1 q hv
  let e := (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 1 q hv).trans
    (CFSG.LocalAnalysis.ComponentInitial.LinearCover.projectiveSpecialLinearEquivProjectiveSL _ _)
  have hK : Nat.card (GaloisField q.p q.exponent) = q.card := by
    rw [GaloisField.card _ _ q.exponent_pos.ne', PrimePower.card_def]
  haveI : Finite (GaloisField q.p q.exponent) := inferInstance
  have hperf : commutator (ValidLieTypeIndex.Group ⟨.A 1 q, hv⟩) = ⊤ := by
    exact commutator_eq_top_of_isSimpleGroup_of_noncomm hsimp a b hab
  have hc := CommWidthLE.of_perfect hperf
  refine CommWidthLE.mono ?_ hc
  have := Nat.card_congr e.toEquiv
  have h2 := natCard_projectiveSL_two_le (K := GaloisField q.p q.exponent)
  simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A]
  rw [this]
  simpa [hK] using h2

/-- Type `A`: uniform width bound for fields of order `≤ K` (any rank). -/
theorem commWidthLE_typeA (K : ℕ) : ∃ δ : ℕ, ∀ (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower),
    d.1 = .A r q → d.fieldOrder ≤ K → CommWidthLE d.Group δ := by
  refine ⟨max 16 (K ^ 4), fun d r q hd hK => ?_⟩
  rcases Nat.lt_or_ge r 2 with h | h
  · have hr1 : r = 1 := by
      obtain ⟨d', hv⟩ := d
      simp only at hd
      subst hd
      have := ((LieTypeIndex.valid_iff _).mp hv).1
      have := (LieTypeIndex.inStandardRange_iff _).mp this
      omega
    subst hr1
    exact CommWidthLE.mono (le_trans (Nat.pow_le_pow_left hK 4) (le_max_right _ _))
      (commWidthLE_typeA_rank_one d q hd)
  · exact CommWidthLE.mono (le_max_left _ _) (commWidthLE_typeA_of_two_le d r q hd h)

end NikolovSegal.Quasisimple.Width
