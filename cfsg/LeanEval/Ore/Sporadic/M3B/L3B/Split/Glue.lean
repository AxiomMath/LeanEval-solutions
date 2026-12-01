module

public import LeanEval.Ore.Sporadic.M3B.L3B.Split.Defs
public import LeanEval.Ore.Sporadic.M3B.BridgeHolds
public import LeanEval.Ore.Sporadic.M3B.Rho
public import LeanEval.Ore.Sporadic.M3B.Conj
public import LeanEval.Ore.Sporadic.M3B.Normal3.Gens

/-!
# `cover_nonfree`, splitting for type `(6,0)`: from the native-word certificates to `H0`

Given `agreeAll eqsA = true` and `agreeAll eqsB = true` (the Monster word checks), the element
`h = ∏ tokH t` of `H0` commutes with `zH0`, has cube `1`, and `ρ h = (a⁻¹ c⁻¹ a⁻¹ d⁻¹ c a d⁻¹)²`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split

open CFSG.KC.KDenseP.Norton CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.AxisCount CFSG.YGroups.Y443
  CFSG.YGroups.Y443Native CFSG.Monster.Generated
open CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge CFSG.LeanEval.Ore.M3B
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

/-- `gw` of a repeated word is the power. -/
theorem gw_powN (k : ℕ) (w : List Native.Gen) : gw (powN k w) = gw w ^ k := by
  induction k with
  | zero => simp [powN, gw_nil]
  | succ k ih =>
    have : powN (k + 1) w = w ++ powN k w := by simp [powN, List.replicate_succ]
    rw [this, gw_append, ih, pow_succ]

/-- `gw` of a `flatMap` depends only on the `gw`-values of the pieces. -/
theorem gw_flatMap_congr {F F' : ℕ → List Native.Gen} :
    ∀ l : List ℕ, (∀ i ∈ l, gw (F i) = gw (F' i)) → gw (l.flatMap F) = gw (l.flatMap F')
  | [], _ => by simp [gw_nil]
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, gw_append, gw_append, h a (by simp),
      gw_flatMap_congr l (fun i hi => h i (by simp [hi]))]

/-- The generator `tbb₂` lies in `H0`. -/
theorem g1_mem : tbb₂ ∈ H0 := H0gens_le (Subgroup.subset_closure (Or.inl (Or.inl rfl)))
/-- The generator `tbb₁ ^ 2` lies in `H0`. -/
theorem g2_mem : tbb₁ ^ 2 ∈ H0 :=
  H0gens_le (Subgroup.subset_closure (Or.inl (Or.inr (Or.inl rfl))))
/-- The generator `tbb₁ tbb₂ tbb₁⁻¹` lies in `H0`. -/
theorem g3_mem : tbb₁ * tbb₂ * tbb₁⁻¹ ∈ H0 :=
  H0gens_le (Subgroup.subset_closure (Or.inl (Or.inr (Or.inr rfl))))
/-- The `Q`-generators `tbq i` lie in `H0`. -/
theorem qh_mem (i : Fin 12) : tbq i ∈ H0 :=
  H0gens_le (Subgroup.subset_closure (Or.inr ⟨i, rfl⟩))

/-- the generators of `H0` used -/
@[expose] noncomputable def g1 : H0 := ⟨tbb₂, g1_mem⟩
@[expose] noncomputable def g2 : H0 := ⟨tbb₁ ^ 2, g2_mem⟩
@[expose] noncomputable def g3 : H0 := ⟨tbb₁ * tbb₂ * tbb₁⁻¹, g3_mem⟩
@[expose] noncomputable def qh (i : Fin 12) : H0 := ⟨tbq i, qh_mem i⟩

/-- the element of `H0` of the token `t` -/
@[expose] noncomputable def tokH : ℕ → H0
  | 0 => g1 | 1 => g1⁻¹ | 2 => g2 | 3 => g2⁻¹ | 4 => g3 | 5 => g3⁻¹
  | k + 6 => if h : k < 12 then qh ⟨k, h⟩ else 1

/-- The native word `tokN t` evaluates to the `H0`-element `tokH t` (`t < 18`). -/
theorem gw_tokN (t : ℕ) (ht : t < 18) : gw (tokN t) = ((tokH t : H0) : Gmat) := by
  have e1 : gw ntbB1 = tbb₁ := gw_tbB1.symm
  have e2 : gw ntbB2 = tbb₂ := gw_tbB2.symm
  have e1i : gw ntbB1i = tbb₁⁻¹ := gw_tbB1_inv
  have e2i : gw ntbB2i = tbb₂⁻¹ := gw_tbB2_inv
  interval_cases t
  · simpa [tokN, tokH, g1] using e2
  · simpa [tokN, tokH, g1] using e2i
  · simp [tokN, tokH, g2, gw_append, e1, pow_two]
  · simp [tokN, tokH, g2, gw_append, e1i, pow_two]
  · simp [tokN, tokH, g3, gw_append, e1, e2, e1i, mul_assoc]
  · simp [tokN, tokH, g3, gw_append, e1, e2i, e1i, mul_assoc]
  · exact gw_tbQ0.symm
  · exact gw_tbQ1.symm
  · exact gw_tbQ2.symm
  · exact gw_tbQ3.symm
  · exact gw_tbQ4.symm
  · exact gw_tbQ5.symm
  · exact gw_tbQ6.symm
  · exact gw_tbQ7.symm
  · exact gw_tbQ8.symm
  · exact gw_tbQ9.symm
  · exact gw_tbQ10.symm
  · exact gw_tbQ11.symm

/-- `gw` of a token word `natW T` is the product of the tokens' `H0`-elements. -/
theorem gw_natW : ∀ T : List ℕ, (∀ t ∈ T, t < 18) →
    gw (natW T) = (T.map (fun t => ((tokH t : H0) : Gmat))).prod
  | [], _ => by simp [natW, gw_nil]
  | t :: T, h => by
    have : natW (t :: T) = natW T ++ tokN t := by simp [natW]
    rw [this, gw_append, gw_tokN t (h t (by simp)), gw_natW T (fun s hs => h s (by simp [hs]))]
    simp

/-- All tokens of `hT` are `< 18`. -/
theorem hT_lt : ∀ t ∈ hT, t < 18 := by decide

/-- the element `h` of `H0` -/
@[expose] noncomputable def hH : H0 := (hT.map tokH).prod

theorem coe_hH : (hH : Gmat) = gw Lh := by
  have h1 : (hH : Gmat) = (hT.map (fun t => ((tokH t : H0) : Gmat))).prod := by
    have := map_list_prod H0.subtype (hT.map tokH)
    simpa [List.map_map, Function.comp_def, hH] using this
  rw [h1, Lh, gw_natW hT hT_lt]

/-- Tokens `6 + i` are the `Q`-generators `qh i`. -/
theorem tokH_six (i : ℕ) (hi : i < 12) : tokH (6 + i) = qh ⟨i, hi⟩ := by
  rw [Nat.add_comm]; simp [tokH, hi]

/-- `zH0 = gw Lz` -/
theorem zH0_eq_gw_Lz : zH0 = gw Lz := by
  rw [zH0_eq bridge_holds]
  have hflat : gw ((List.range 12).flatMap (fun i => powN (zv.getD i 0) (tokN (6 + i)))) =
      gw ((List.range 12).flatMap (fun i => powL (zV.getD i 0) (qN i))) := by
    refine gw_flatMap_congr _ fun i hi => ?_
    have hi' : i < 12 := List.mem_range.1 hi
    have e : ((tokH (6 + i) : H0) : Gmat) = gw (qN i) := by
      rw [tokH_six i hi']
      exact gw_tbQ_qN ⟨i, hi'⟩
    rw [gw_powN, tb_gw_powL, gw_tokN (6 + i) (by omega), e]
    simp [zv, zV]
  have ht : gw ntbW = gw tN := gw_ntbW_tN
  have h2 : gw ntbB2 = tbb₂ := gw_tbB2.symm
  unfold Lz qWordOf
  simp only [gw_append, gw_powN, tb_gw_powL, hflat, ht, h2]
  group

/-- `ρ` maps `g1` to `gen1`. -/
theorem rhoH0_g1 : rhoH0 g1 = gen1 := rhoL_b₂

/-- `ρ` maps `g2` to `gen2`. -/
theorem rhoH0_g2 : rhoH0 g2 = gen2 := by
  have e : (⟨tbb₁ ^ 2, g2_mem.1⟩ : tbL) = ⟨tbb₁, tbb₁_mem⟩ ^ 2 := rfl
  show rhoL ⟨tbb₁ ^ 2, g2_mem.1⟩ = gen2
  rw [e, map_pow, rhoL_b₁]; rfl

/-- `ρ` maps `g3` to `gen3`. -/
theorem rhoH0_g3 : rhoH0 g3 = gen3 := by
  have e : (⟨tbb₁ * tbb₂ * tbb₁⁻¹, g3_mem.1⟩ : tbL) =
      ⟨tbb₁, tbb₁_mem⟩ * ⟨tbb₂, tbb₂_mem⟩ * ⟨tbb₁, tbb₁_mem⟩⁻¹ := rfl
  show rhoL ⟨tbb₁ * tbb₂ * tbb₁⁻¹, g3_mem.1⟩ = gen3
  rw [e, map_mul, map_mul, map_inv, rhoL_b₁, rhoL_b₂]; rfl

/-- `ρ` kills the `Q`-generators. -/
theorem rhoH0_qh (i : Fin 12) : rhoH0 (qh i) = 1 := rhoL_q _ (tbq_mem i)

/-- the `ρ`-image of a token -/
@[expose] noncomputable def tokR : ℕ → GL (Fin 12) (ZMod 3)
  | 0 => gen1 | 1 => gen1⁻¹ | 2 => gen2 | 3 => gen2⁻¹ | 4 => gen3 | 5 => gen3⁻¹ | _ => 1

/-- `ρ` of a token is the corresponding generator word letter `tokR t`. -/
theorem rho_tok (t : ℕ) : rhoH0 (tokH t) = tokR t := by
  match t with
  | 0 => simp [tokH, tokR, rhoH0_g1]
  | 1 => simp [tokH, tokR, rhoH0_g1]
  | 2 => simp [tokH, tokR, rhoH0_g2]
  | 3 => simp [tokH, tokR, rhoH0_g2]
  | 4 => simp [tokH, tokR, rhoH0_g3]
  | 5 => simp [tokH, tokR, rhoH0_g3]
  | k + 6 =>
    by_cases hk : k < 12
    · simp [tokH, tokR, hk, rhoH0_qh]
    · simp [tokH, tokR, hk]

/-- the word `(a⁻¹ c⁻¹ a⁻¹ d⁻¹ c a d⁻¹)²` in the letters `1, 2, 3 = gen1, gen2, gen3` -/
@[expose] def R0w : List ℤ := [-1, -2, -1, -3, 2, 1, -3, -1, -2, -1, -3, 2, 1, -3]

theorem rhoH0_hH : rhoH0 hH = CFSG.LeanEval.Ore.M3B.N3.Wg R0w := by
  have h1 : rhoH0 hH = (hT.map tokR).prod := by
    rw [hH, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left (fun t _ => rho_tok t))
  rw [h1]
  simp [hT, tokR, R0w, CFSG.LeanEval.Ore.M3B.N3.Wg, CFSG.LeanEval.Ore.M3B.N3.lg,
    CFSG.LeanEval.Ore.M3B.N3.genU, mul_assoc]

/-- **the splitting element**: given the two Monster word checks. -/
theorem exists_split (hA : agreeAll eqsA = true) (hB : agreeAll eqsB = true) :
    ∃ h : H0, rhoH0 h = CFSG.LeanEval.Ore.M3B.N3.Wg R0w ∧ (h : Gmat) * zH0 = zH0 * h ∧
      (h : Gmat) ^ 3 = 1 := by
  refine ⟨hH, rhoH0_hH, ?_, ?_⟩
  · have : gw (Lz ++ Lh) = gw (Lh ++ Lz) :=
      agreeAll_sound hA (Lz ++ Lh, Lh ++ Lz) (by rw [eqsA]; exact List.mem_singleton_self _)
    rw [gw_append, gw_append] at this
    rw [coe_hH, zH0_eq_gw_Lz]
    exact this
  · have : gw (Lh ++ Lh ++ Lh) = gw ([] : List Native.Gen) :=
      agreeAll_sound hB (Lh ++ Lh ++ Lh, ([] : List Native.Gen))
        (by rw [eqsB]; exact List.mem_singleton_self _)
    rw [gw_append, gw_append, gw_nil] at this
    rw [coe_hH, pow_three]
    exact this

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split
