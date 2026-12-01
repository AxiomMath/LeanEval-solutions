module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Sporadic.Bridge.M11
public import LeanEval.Ore.Sporadic.Cert
public import LeanEval.Ore.Sporadic.M11Cert

/-!
# Ore's conjecture for the sporadic group `M11`

Every element of `M11` (order 7920, native carrier
`CFSG.Blueprint.NativeSporadic.M11`) is a commutator.

Route: explicit generators and a kernel-checked (`decide +kernel`) certificate: every element of the group, enumerated as words in the two generators, is shown to be a commutator via `ore_of_cert`.

Reference: ATLAS of Finite Groups (Conway et al., 1985), p. 18; Ore, *Some remarks on
commutators* (1951).
-/

public section

namespace CFSG.LeanEval.Ore

open Equiv Sporadic Sporadic.M11Cert

/-- Each letter of the generator word alphabet lies in the native `M11` subgroup. -/
theorem M11Cert_letter_mem (k : ℕ) : letter k ∈ CFSG.Blueprint.NativeSporadic.M11 := by
  unfold letter
  split
  · exact CFSG.Sporadic.Bridge.M11.gen_mem 0
  · exact Subgroup.inv_mem _ (CFSG.Sporadic.Bridge.M11.gen_mem 0)
  · exact CFSG.Sporadic.Bridge.M11.gen_mem 1
  · exact Subgroup.inv_mem _ (CFSG.Sporadic.Bridge.M11.gen_mem 1)

/-- The native subgroup `M11` has at most `7920` elements (transported from the TauCeti bridge). -/
theorem M11Cert_card : Nat.card CFSG.Blueprint.NativeSporadic.M11 ≤ 7920 := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.M11.nonempty_mulEquiv
  rw [Nat.card_congr e.toEquiv]
  exact CFSG.Sporadic.Bridge.M11.tauCeti_finite_card_le.2

/-- The kernel-checked certificate: the enumerated word data shows every group element is a commutator. -/
theorem M11Cert_ok :
    certOK 11 ((List.range 4).map fun k => cd (letter k)) (wData.map (dec 40)) bData = true := by
  -- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
  set_option maxHeartbeats 0 in
  decide +kernel

/-- The certificate lists exactly `7920` group elements. -/
theorem M11Cert_len : bData.length = 7920 := by
  decide +kernel

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `M11`, in its native carrier. -/
theorem ore_sporadic_M11 [Finite (Carrier .M11)] [IsSimpleGroup (Carrier .M11)]
    (hnc : ¬ IsMulCommutative (Carrier .M11)) :
    commutatorSet (Carrier .M11) = Set.univ :=
  ore_of_cert CFSG.Blueprint.NativeSporadic.M11 (N := 7920) M11Cert_card letter
    M11Cert_letter_mem _ _ M11Cert_len M11Cert_ok

end CFSG.LeanEval.Ore
