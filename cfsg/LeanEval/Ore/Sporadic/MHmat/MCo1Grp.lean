module

public import LeanEval.Ore.Sporadic.MHmat.Bit24
public import LeanEval.Ore.Sporadic.MHmat.MCo1

/-!
# M H-Hmat: words in the Co1 seeds, evaluated by `24`-row bitmask arithmetic

Letter codes: `0 = A`, `1 = A⁻¹ (= A)`, `2 = B`, `3 = B⁻¹ (= B²)`, where `A, B` are the native Co1 seeds
(`seedA`, `seedB`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Blueprint CFSG.Monster.Existence.Co1Bridge CFSG.Sporadic.SmallF2

local notation "Mt" => Matrix (Fin 24) (Fin 24) (ZMod 2)

@[expose] def Aarr24 : List ℕ := [14568742, 8730514, 16056698, 3053411, 7222122, 11550909, 6184221, 8477716, 11437002, 10461699, 6969765, 13973477, 1322595, 15457769, 1328873, 13337339, 10191992, 3643281, 15394642, 8995024, 9732588, 6652923, 12246250, 12562466]
@[expose] def Barr24 : List ℕ := [6360623, 14740635, 11798632, 6366879, 7578691, 12993865, 16345908, 15448472, 7321200, 2745588, 9841156, 1296923, 6426820, 2765237, 12296090, 4376699, 12707437, 5432847, 14747083, 16526157, 2229586, 2736718, 1418073, 12866597]
/-- `B⁻¹ = B²` -/
@[expose] def Biarr24 : List ℕ := mulL24 Barr24 Barr24

@[expose] def letterL24 : ℕ → List ℕ
  | 0 => Aarr24
  | 1 => Aarr24
  | 2 => Barr24
  | 3 => Biarr24
  | _ => idL24

@[expose] def wordL24 (L : List ℕ) : List ℕ := L.foldl (fun acc l => mulL24 acc (letterL24 l)) idL24

theorem len_A24 : Aarr24.length = 24 := by decide +kernel
theorem len_B24 : Barr24.length = 24 := by decide +kernel
theorem len_Bi24 : Biarr24.length = 24 := by decide +kernel
theorem len_id24 : idL24.length = 24 := by decide +kernel
theorem Aarr24_sq : mulL24 Aarr24 Aarr24 = idL24 := by decide +kernel
theorem Barr24_cube : mulL24 Barr24 Biarr24 = idL24 := by decide +kernel
theorem Barr24_cube' : mulL24 Biarr24 Barr24 = idL24 := by decide +kernel
theorem rowsA_eq : CFSG.Sporadic.Co1.Native.co1Data.rowsA.toList = Aarr24 := by decide +kernel
theorem rowsB_eq : CFSG.Sporadic.Co1.Native.co1Data.rowsB.toList = Barr24 := by decide +kernel

theorem letterL24_len (l : ℕ) : (letterL24 l).length = 24 := by
  rcases l with _ | _ | _ | _ | l
  · exact len_A24
  · exact len_A24
  · exact len_B24
  · exact len_Bi24
  · exact len_id24

theorem bitM24_foldl (L : List ℕ) : ∀ acc : List ℕ, acc.length = 24 →
    bitM24 (L.foldl (fun acc l => mulL24 acc (letterL24 l)) acc) =
      bitM24 acc * (L.map fun l => bitM24 (letterL24 l)).prod := by
  induction L with
  | nil => intro acc _; simp
  | cons l L ih =>
    intro acc hacc
    rw [List.foldl_cons, ih _ (by rw [length_mulL24]; exact hacc), bitM_mulL24 _ _ (letterL24_len l),
      List.map_cons, List.prod_cons, mul_assoc]

theorem bitM24_wordL24 (L : List ℕ) :
    bitM24 (wordL24 L) = (L.map fun l => bitM24 (letterL24 l)).prod := by
  rw [wordL24, bitM24_foldl L _ len_id24, bitM_id24, one_mul]

theorem rowsMatrix_bitM24 (R : Array ℕ) : rowsMatrix 24 R = bitM24 R.toList := by
  ext i j
  simp [rowsMatrix, bitM24, toVecD, List.getD_eq_getElem?_getD]

theorem aMat_eq : aMat = bitM24 Aarr24 := by
  rw [aMat_def, rowsMatrix_bitM24, rowsA_eq]

theorem bMat_eq : bMat = bitM24 Barr24 := by
  rw [bMat_def, rowsMatrix_bitM24, rowsB_eq]

/-- the matrix embedding of `Co1` -/
@[expose] noncomputable def epsC : NativeSporadic.Co1 →* GL (Fin 24) (ZMod 2) :=
  Units.map (Submonoid.subtype _)

theorem epsC_injective : Function.Injective epsC :=
  Units.map_injective (Submonoid.subtype_injective _)

theorem coe_epsC (x : NativeSporadic.Co1) : ((epsC x : GL (Fin 24) (ZMod 2)) : Mt) =
    (x : Mt) := rfl

theorem seedA_sq : seedA * seedA = 1 := by
  apply epsC_injective; apply Units.ext
  show (seedA : Mt) * (seedA : Mt) = 1
  rw [coe_seedA, aMat_eq, ← bitM_mulL24 _ _ len_A24, Aarr24_sq, bitM_id24]

theorem seedB_cube : seedB * (seedB * seedB) = 1 := by
  apply epsC_injective; apply Units.ext
  show (seedB : Mt) * ((seedB : Mt) * (seedB : Mt)) = 1
  rw [coe_seedB, bMat_eq, ← bitM_mulL24 Barr24 Barr24 len_B24,
    ← bitM_mulL24 Barr24 (mulL24 Barr24 Barr24) (by simp [length_mulL24, len_B24])]
  have := Barr24_cube
  unfold Biarr24 at this
  rw [this, bitM_id24]

end CFSG.LeanEval.Ore.M
