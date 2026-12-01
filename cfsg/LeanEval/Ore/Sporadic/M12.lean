module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Sporadic.Bridge.M12
public import LeanEval.Ore.Sporadic.M12Part0
public import LeanEval.Ore.Sporadic.M12Part1
public import LeanEval.Ore.Sporadic.M12Part2
public import LeanEval.Ore.Sporadic.M12Part3
public import LeanEval.Ore.Sporadic.M12Part4
public import LeanEval.Ore.Sporadic.M12Part5
public import LeanEval.Ore.Sporadic.M12Part6
public import LeanEval.Ore.Sporadic.M12Part7
public import LeanEval.Ore.Sporadic.M12Part8
public import LeanEval.Ore.Sporadic.M12Part9
public import LeanEval.Ore.Sporadic.M12Part10
public import LeanEval.Ore.Sporadic.M12Part11
public import LeanEval.Ore.Sporadic.M12Part12
public import LeanEval.Ore.Sporadic.M12Part13
public import LeanEval.Ore.Sporadic.M12Part14
public import LeanEval.Ore.Sporadic.M12Part15
public import LeanEval.Ore.Sporadic.M12Part16
public import LeanEval.Ore.Sporadic.M12Part17
public import LeanEval.Ore.Sporadic.M12Part18
public import LeanEval.Ore.Sporadic.M12Part19

/-!
# Ore's conjecture for the sporadic group `M12`

Every element of `M12` (order 95040, native carrier
`CFSG.Blueprint.NativeSporadic.M12`) is a commutator.

Route: explicit generators and a chunked kernel-checked certificate (`decide +kernel`) assembled via `ore_of_certChunks`; chunk data is generated in the `M12PartN` files.

Reference: ATLAS of Finite Groups (Conway et al., 1985), p. 31; Ore, *Some remarks on
commutators* (1951).
-/

public section

namespace CFSG.LeanEval.Ore

open Equiv Sporadic Sporadic.M12Cert

/-- Each letter of the generator word alphabet lies in the native `M12` subgroup. -/
theorem M12Cert_letter_mem (k : ℕ) : letter k ∈ CFSG.Blueprint.NativeSporadic.M12 := by
  unfold letter
  split
  · exact CFSG.Sporadic.Bridge.M12.gen_mem 0
  · exact Subgroup.inv_mem _ (CFSG.Sporadic.Bridge.M12.gen_mem 0)
  · exact CFSG.Sporadic.Bridge.M12.gen_mem 1
  · exact Subgroup.inv_mem _ (CFSG.Sporadic.Bridge.M12.gen_mem 1)

/-- The native subgroup `M12` has at most `95040` elements (transported from the TauCeti bridge). -/
theorem M12Cert_card : Nat.card CFSG.Blueprint.NativeSporadic.M12 ≤ 95040 := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.M12.nonempty_mulEquiv
  rw [Nat.card_congr e.toEquiv]
  exact CFSG.Sporadic.Bridge.M12.tauCeti_finite_card_le.2

/-- The kernel-checked word table of the `M12` certificate is consistent. -/
theorem M12Cert_tab : tabPart 12 tabs W = true := by
  -- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
  set_option maxHeartbeats 0 in
  decide +kernel

/-- The list of the twenty certificate chunks of `M12`. -/
@[expose] def chunks : List (List ℕ) := [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19]

/-- Folding the twenty chunk checks gives the expected total certificate value. -/
theorem M12Cert_chunks : allChunks 12 tabs W 0 chunks = some 8842413667692 := by
  unfold chunks
  exact (allChunks_cons _ part0).trans ((allChunks_cons _ part1).trans ((allChunks_cons _ part2).trans ((allChunks_cons _ part3).trans ((allChunks_cons _ part4).trans ((allChunks_cons _ part5).trans ((allChunks_cons _ part6).trans ((allChunks_cons _ part7).trans ((allChunks_cons _ part8).trans ((allChunks_cons _ part9).trans ((allChunks_cons _ part10).trans ((allChunks_cons _ part11).trans ((allChunks_cons _ part12).trans ((allChunks_cons _ part13).trans ((allChunks_cons _ part14).trans ((allChunks_cons _ part15).trans ((allChunks_cons _ part16).trans ((allChunks_cons _ part17).trans ((allChunks_cons _ part18).trans ((allChunks_cons _ part19).trans (allChunks_nil _ _ _ _))))))))))))))))))))

/-- The chunks list exactly `95040` group elements. -/
theorem M12Cert_len : chunks.flatten.length = 95040 := by
  simp only [chunks, List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil]
  decide +kernel

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `M12`, in its native carrier. -/
theorem ore_sporadic_M12 [Finite (Carrier .M12)] [IsSimpleGroup (Carrier .M12)]
    (hnc : ¬ IsMulCommutative (Carrier .M12)) :
    commutatorSet (Carrier .M12) = Set.univ :=
  ore_of_certChunks CFSG.Blueprint.NativeSporadic.M12 (N := 95040) M12Cert_card letter
    M12Cert_letter_mem W chunks M12Cert_len _ M12Cert_tab M12Cert_chunks

end CFSG.LeanEval.Ore
