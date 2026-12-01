module

public import CFSG.Sporadic.J1
public import LeanEval.Ore.Sporadic.MatCert
public import LeanEval.Ore.Sporadic.J1Build
public import LeanEval.Ore.Sporadic.ParLab
public import LeanEval.Ore.Basic
public import LeanEval.Ore.Sporadic.J1Chunks.C0
public import LeanEval.Ore.Sporadic.J1Chunks.C1
public import LeanEval.Ore.Sporadic.J1Chunks.C2
public import LeanEval.Ore.Sporadic.J1Chunks.C3
public import LeanEval.Ore.Sporadic.J1Chunks.C4
public import LeanEval.Ore.Sporadic.J1Chunks.C5
public import LeanEval.Ore.Sporadic.J1Chunks.C6
public import LeanEval.Ore.Sporadic.J1Chunks.C7
public import LeanEval.Ore.Sporadic.J1Chunks.C8
public import LeanEval.Ore.Sporadic.J1Chunks.C9
public import LeanEval.Ore.Sporadic.J1Chunks.C10
public import LeanEval.Ore.Sporadic.J1Chunks.C11
public import LeanEval.Ore.Sporadic.J1Chunks.C12
public import LeanEval.Ore.Sporadic.J1Chunks.C13
public import LeanEval.Ore.Sporadic.J1Chunks.C14
public import LeanEval.Ore.Sporadic.J1Chunks.C15
public import LeanEval.Ore.Sporadic.J1Chunks.C16
public import LeanEval.Ore.Sporadic.J1Chunks.C17
public import LeanEval.Ore.Sporadic.J1Chunks.C18
public import LeanEval.Ore.Sporadic.J1Chunks.C19
public import LeanEval.Ore.Sporadic.J1Chunks.C20
public import LeanEval.Ore.Sporadic.J1Chunks.C21
public import LeanEval.Ore.Sporadic.J1Chunks.C22
public import LeanEval.Ore.Sporadic.J1Chunks.C23
public import LeanEval.Ore.Sporadic.J1Chunks.C24
public import LeanEval.Ore.Sporadic.J1Chunks.C25
public import LeanEval.Ore.Sporadic.J1Chunks.C26
public import LeanEval.Ore.Sporadic.J1Chunks.C27
public import LeanEval.Ore.Sporadic.J1Chunks.C28
public import LeanEval.Ore.Sporadic.J1Chunks.C29
public import LeanEval.Ore.Sporadic.J1Chunks.C30
public import LeanEval.Ore.Sporadic.J1Chunks.C31
public import LeanEval.Ore.Sporadic.J1Chunks.C32
public import LeanEval.Ore.Sporadic.J1Chunks.C33
public import LeanEval.Ore.Sporadic.J1Chunks.C34
public import LeanEval.Ore.Sporadic.J1Chunks.C35

/-!
# Ore's conjecture for the sporadic group `J1`

Every element of `J1` (order 175560, native carrier
`CFSG.Blueprint.NativeSporadic.J1`) is a commutator.

Route: the 7-dimensional representation over `ZMod 11` with a kernel-checked orbit/word-table certificate via `ore_of_matcert`, transported to the native carrier.

Reference: ATLAS of Finite Groups (Conway et al., 1985), p. 36; Ore, *Some remarks on
commutators* (1951).
-/

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

public section

namespace CFSG.LeanEval.Ore

open CFSG.Sporadic.J1 CFSG.LeanEval.Ore.Sporadic CFSG.ProperTwoGeneratedCore

/-- The defining 7-dimensional representation of `J1` over `ZMod 11`. -/
noncomputable def ρJ1 : J →* Matrix (Fin 7) (Fin 7) (ZMod 11) where
  toFun := mat
  map_one' := mat_one
  map_mul' := mat_mul

/-- The letter alphabet for words in the generators `a`, `b` of `J1` (`a, a, b, b²`). -/
@[expose] noncomputable def ltJ1 : ℕ → J
  | 0 => a
  | 1 => a
  | 2 => b
  | _ => b * b

/-- The first generator `a` of `J1` is an involution. -/
theorem a_mul_a : a * a = 1 := by rw [← pow_two]; exact a_sq

/-- The second generator `b` of `J1` has order dividing three. -/
theorem b_mul_b_mul_b : b * b * b = 1 := by rw [← pow_three']; exact b_cube

/-- Letters `2m` and `2m+1` are mutually inverse (`k ^^^ 1` pairing). -/
theorem ltJ1_inv : ∀ k < 4, ltJ1 (k ^^^ 1) = (ltJ1 k)⁻¹ := by
  intro k hk
  have h1 : a⁻¹ = a := inv_eq_of_mul_eq_one_right a_mul_a
  have h2 : (b * b)⁻¹ = b := inv_eq_of_mul_eq_one_right b_mul_b_mul_b
  have h3 : b⁻¹ = b * b := inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact b_mul_b_mul_b)
  interval_cases k
  · simp [ltJ1, h1]
  · simp [ltJ1, h1]
  · simp [ltJ1, h3]
  · simp [ltJ1, h2]

/-- The base vector in `(ZMod 11)^7` used by the orbit certificate. -/
@[expose] def v0J1 : Fin 7 → ZMod 11 := fun i => (([3, 9, 9, 6, 0, 6, 1] : List ℕ).getD i 0 : ℕ)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- The tabulated letter matrices agree with the representation `ρJ1`. -/
theorem letM_ok : ∀ k < 4, Sporadic.J1Tab.letM.getD k 0 =
    cM Sporadic.J1Tab.D (ρJ1 (ltJ1 k)) := by
  intro k hk
  interval_cases k
  · show _ = cM _ j1_first_matrix
    decide +kernel
  · show _ = cM _ j1_first_matrix
    decide +kernel
  · show _ = cM _ j1_second_matrix
    decide +kernel
  · show _ = cM _ (j1_second_matrix * j1_second_matrix)
    decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- The certificate's identity encoding agrees with the identity matrix. -/
theorem idc_ok : cM Sporadic.J1Tab.D (1 : Matrix (Fin 7) (Fin 7) (ZMod 11)) = Sporadic.J1Tab.idc := by
  decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- The certificate's encoded base vector agrees with `v0J1`. -/
theorem v0_ok : cV Sporadic.J1Tab.D v0J1 = Sporadic.J1Tab.v0c := by
  decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- Parent pointers in the orbit tree point strictly backwards. -/
theorem par_ok : ∀ k < Sporadic.J1Tab.s, 0 < k → Sporadic.J1Tab.par.getD k 0 < k := by
  have hl : Sporadic.J1Tab.par.length = Sporadic.J1Tab.s := by decide +kernel
  have hb : parAux Sporadic.J1Tab.par 0 = true := by decide +kernel
  intro k hk hk0
  have := parAux_spec _ 0 hb k (by omega) (by omega)
  simpa using this

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- Edge labels in the orbit tree are valid letters (`< 4`). -/
theorem lab_ok : ∀ k < Sporadic.J1Tab.s, Sporadic.J1Tab.lab.getD k 0 < 4 := by
  have hl : Sporadic.J1Tab.lab.length = Sporadic.J1Tab.s := by decide +kernel
  have hb : Sporadic.J1Tab.lab.all (fun x => decide (x < 4)) = true := by decide +kernel
  intro k hk
  exact labAll_spec _ hb k (by omega)

open CFSG.LeanEval.Ore.Sporadic.J1Tab in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- Ore's conjecture for the abstract group `J1`: every element is a commutator. -/
theorem J_ore : commutatorSet J = Set.univ := by
  have hfin : Finite J := Nat.finite_of_card_ne_zero (by rw [card_J]; norm_num)
  refine ore_of_matcert ρJ1 (D := Sporadic.J1Tab.D) (by decide) (by decide) ltJ1 ltJ1_inv
    Sporadic.J1Tab.letM Sporadic.J1Tab.par Sporadic.J1Tab.lab letM_ok Sporadic.J1Tab.s par_ok
    lab_ok v0J1 (S := Sporadic.J1Tab.S) (T := Sporadic.J1Tab.T) (W := Sporadic.J1Tab.W) ?_
    175560 (le_of_eq card_J) [(5000, X0, lo1), (5000, X1, lo2), (5000, X2, lo3), (5000, X3, lo4), (5000, X4, lo5), (5000, X5, lo6), (5000, X6, lo7), (5000, X7, lo8), (5000, X8, lo9), (5000, X9, lo10), (5000, X10, lo11), (5000, X11, lo12), (5000, X12, lo13), (5000, X13, lo14), (5000, X14, lo15), (5000, X15, lo16), (5000, X16, lo17), (5000, X17, lo18), (5000, X18, lo19), (5000, X19, lo20), (5000, X20, lo21), (5000, X21, lo22), (5000, X22, lo23), (5000, X23, lo24), (5000, X24, lo25), (5000, X25, lo26), (5000, X26, lo27), (5000, X27, lo28), (5000, X28, lo29), (5000, X29, lo30), (5000, X30, lo31), (5000, X31, lo32), (5000, X32, lo33), (5000, X33, lo34), (5000, X34, lo35), (560, X35, lo36)] ?_ (by decide +kernel)
  · rw [idc_ok, v0_ok]
    exact Sporadic.J1Tab.build_ok
  · exact ⟨chunk0, by decide +kernel, chunk1, by decide +kernel, chunk2, by decide +kernel, chunk3, by decide +kernel, chunk4, by decide +kernel, chunk5, by decide +kernel, chunk6, by decide +kernel, chunk7, by decide +kernel, chunk8, by decide +kernel, chunk9, by decide +kernel, chunk10, by decide +kernel, chunk11, by decide +kernel, chunk12, by decide +kernel, chunk13, by decide +kernel, chunk14, by decide +kernel, chunk15, by decide +kernel, chunk16, by decide +kernel, chunk17, by decide +kernel, chunk18, by decide +kernel, chunk19, by decide +kernel, chunk20, by decide +kernel, chunk21, by decide +kernel, chunk22, by decide +kernel, chunk23, by decide +kernel, chunk24, by decide +kernel, chunk25, by decide +kernel, chunk26, by decide +kernel, chunk27, by decide +kernel, chunk28, by decide +kernel, chunk29, by decide +kernel, chunk30, by decide +kernel, chunk31, by decide +kernel, chunk32, by decide +kernel, chunk33, by decide +kernel, chunk34, by decide +kernel, chunk35, by decide +kernel, trivial⟩

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `J1`, in its native carrier. -/
theorem ore_sporadic_J1 [Finite (Carrier .J1)] [IsSimpleGroup (Carrier .J1)]
    (hnc : ¬ IsMulCommutative (Carrier .J1)) :
    commutatorSet (Carrier .J1) = Set.univ :=
  commutatorSet_eq_univ_of_mulEquiv (G := CFSG.Blueprint.NativeSporadic.J1) (H := J) nativeEquiv J_ore

end CFSG.LeanEval.Ore
