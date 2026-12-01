module

public import LeanEval.Ore.Sporadic.Local.BA.Co2Link

/-!
# B-A4: words in `Co2` and the conjugator `T`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.Co2Cert CFSG.Monster.B

local notation "Mt" => Matrix (Fin 22) (Fin 22) (ZMod 2)

theorem memA : co2A1 ∈ seedMonoid 2 22 1 Co2Seed1 Co2Seed2 :=
  Submonoid.subset_closure (Set.mem_insert _ _)

theorem memB : co2A2 ∈ seedMonoid 2 22 1 Co2Seed1 Co2Seed2 :=
  Submonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem hAA : co2A1 * co2A1 = 1 := by
  rw [co2A1_eq, ← bitM_mulL _ _ len_A, Aarr_sq, bitM_id]

theorem len_Bi' : (mulL Barr (mulL Barr Barr)).length = 22 := by
  simp [length_mulL, len_B]

theorem bitM_Bi : bitM Biarr = co2A2 * (co2A2 * (co2A2 * co2A2)) := by
  rw [Biarr, bitM_mulL _ _ (by simp [length_mulL, len_B]), bitM_mulL _ _ (by simp [length_mulL, len_B]),
    bitM_mulL _ _ len_B, co2A2_eq]

theorem memBi : bitM Biarr ∈ seedMonoid 2 22 1 Co2Seed1 Co2Seed2 := by
  rw [bitM_Bi]
  exact Submonoid.mul_mem _ memB (Submonoid.mul_mem _ memB (Submonoid.mul_mem _ memB memB))

theorem hB1 : co2A2 * bitM Biarr = 1 := by
  rw [co2A2_eq, ← bitM_mulL _ _ len_Bi, B_inv1, bitM_id]

theorem hB2 : bitM Biarr * co2A2 = 1 := by
  rw [co2A2_eq, ← bitM_mulL _ _ len_B, B_inv2, bitM_id]

/-- the seed `A` as an element of `Co2` -/
@[expose] noncomputable def ua : Co2 := ⟨⟨co2A1, memA⟩, ⟨co2A1, memA⟩, Subtype.ext hAA, Subtype.ext hAA⟩

/-- the seed `B` as an element of `Co2` -/
@[expose] noncomputable def ub : Co2 :=
  ⟨⟨co2A2, memB⟩, ⟨bitM Biarr, memBi⟩, Subtype.ext hB1, Subtype.ext hB2⟩

@[expose] noncomputable def letterE : ℕ → Co2
  | 0 => ua
  | 1 => ua⁻¹
  | 2 => ub
  | 3 => ub⁻¹
  | _ => 1

/-- evaluation of a word (codes `0 = A`, `1 = A⁻¹`, `2 = B`, `3 = B⁻¹`) in `Co2` -/
@[expose] noncomputable def evalWord (L : List ℕ) : Co2 := (L.map letterE).prod

/-- the matrix embedding of `Co2` -/
@[expose] noncomputable def eps : Co2 →* GL (Fin 22) (ZMod 2) := Units.map (Submonoid.subtype _)

theorem eps_injective : Function.Injective eps :=
  Units.map_injective (Submonoid.subtype_injective _)

theorem coe_eps_letter (l : ℕ) : ((eps (letterE l) : GL (Fin 22) (ZMod 2)) : Mt) = bitM (letterL l) := by
  rcases l with _ | _ | _ | _ | l
  · exact co2A1_eq
  · exact co2A1_eq
  · exact co2A2_eq
  · rfl
  · exact bitM_id.symm

theorem coe_eps_eval (L : List ℕ) :
    ((eps (evalWord L) : GL (Fin 22) (ZMod 2)) : Mt) = bitM (wordL L) := by
  rw [bitM_wordL]
  induction L with
  | nil => simp [evalWord]
  | cons l L ih =>
    simp only [evalWord, List.map_cons, List.prod_cons, map_mul, Units.val_mul] at ih ⊢
    rw [ih, coe_eps_letter]

/-- the conjugator `T` -/
@[expose] noncomputable def Tu : GL (Fin 22) (ZMod 2) :=
  ⟨bitM Tarr, bitM Tiarr, by rw [← bitM_mulL _ _ len_Ti, T_inv1, bitM_id],
    by rw [← bitM_mulL _ _ len_T, T_inv2, bitM_id]⟩

theorem decMat_r1 : Max2.decMat Max2.Native.r1Rows = bitM r1Lit := by
  ext i j
  rw [Max2.decMat, Matrix.of_apply, CFSG.Monster.Code.bvec_apply, bitM, Matrix.of_apply, r1_lit' i]

theorem decMat_r2 : Max2.decMat Max2.Native.r2Rows = bitM r2Lit := by
  ext i j
  rw [Max2.decMat, Matrix.of_apply, CFSG.Monster.Code.bvec_apply, bitM, Matrix.of_apply, r2_lit' i]

theorem conj_R1 : Tu * Max2.R1u * Tu⁻¹ = eps (evalWord w1) := by
  apply Units.ext
  show bitM Tarr * ((Max2.R1u : GL (Fin 22) (ZMod 2)) : Mt) * bitM Tiarr = _
  rw [Max2.coe_R1u, decMat_r1, coe_eps_eval, word1_check, bitM_mulL _ _ len_Ti,
    bitM_mulL _ _ len_r1]

theorem conj_R2 : Tu * Max2.R2u * Tu⁻¹ = eps (evalWord w2) := by
  apply Units.ext
  show bitM Tarr * ((Max2.R2u : GL (Fin 22) (ZMod 2)) : Mt) * bitM Tiarr = _
  rw [Max2.coe_R2u, decMat_r2, coe_eps_eval, word2_check, bitM_mulL _ _ len_Ti,
    bitM_mulL _ _ len_r2]

end CFSG.LeanEval.Ore.Sporadic.Local.BA
