module

public import Certificates.Kernel.SporSch.Ly.Syl2190
public import CFSG.Sporadic.Schreier.LySylow

/-!
# Lyons group: kernel-checked commutator witnesses in `C(lyz) = 2.A₁₁`

For each of the 31 conjugacy classes of `A₁₁` we fix a representative word `a_k` over the strong
generators `cStar 1 … cStar 12` of `lyC` and exhibit words `x, y` with `⁅x, y⁆ = a_k` and
`⁅x', y'⁆ = a_k · lyz`, checked on packed `111 × 111` matrices over `𝔽₅` (`wordR`).
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyEven

open CFSG.KC.Enum CFSG.KS CFSG.KC.Ord CFSG.KS.SporSch.LyM CFSG.KD.OrdLy CFSG.KS.SporSch.LySyl
open CFSG.Sporadic.Ly CFSG.Sporadic.Ly.Native CFSG.Sporadic.LySchreier CFSG.Sporadic.LySchreier.Native
open CFSG.Sporadic.He.Native
open CertificateChecks.KernelSporSch CertificateChecks.KernelSporSch.LyBS
open CertificateChecks.KernelSporSch.LyBSF CertificateChecks.KernelSporSch.LyR3E

local notation "U" X:max => unpackL 111 12 1332 X

/-- packed word over the strong generators `cStar` -/
@[expose] noncomputable def PW (w : List Int) : Nat :=
  wordR 5 12 1332 111 8 L H CM RM (CFx 12) (CIx 12) ONE w

theorem repM_PW (w : List Int) : RepM (U (PW w)) (evalWord cStar w) ∧ vld (PW w) = true := by
  have h := repM_evalWordM (g := fun i => (pairAt csArr i).1) (gi := fun i => (pairAt csArr i).2)
    (gJ := cStar) (fun k => (repM_csArr k).1) (fun k => (repM_csArr k).2) w
  simp only [csArr_def, b4_eq] at h
  obtain ⟨e, v⟩ := word_of (G := CFx 12) (GI := CIx 12) csCF csCI
    (fun i => (vCFx le_rfl i).1) (fun i => (vCFx le_rfl i).2) w
  rw [e] at h
  exact ⟨h, v⟩

theorem repM_A : RepM (U A) lyz := by
  have h := repM_matA
  rw [matA_eq] at h
  exact h

/-- a successful packed check `x y = t y x` shows `t` is a commutator -/
theorem comm_of_check {T : Nat} {t : J} (hT : RepM (U T) t) (hvT : vld T = true)
    (wx wy : List Int) (h : Nat.beq (mul (PW wx) (PW wy)) (mul T (mul (PW wy) (PW wx))) = true) :
    t ∈ commutatorSet J := by
  obtain ⟨hx, vx⟩ := repM_PW wx
  obtain ⟨hy, vy⟩ := repM_PW wy
  have e := Nat.eq_of_beq_eq_true h
  have h1 : RepM (U (mul (PW wx) (PW wy))) (evalWord cStar wx * evalWord cStar wy) := by
    have := hx.mul hy
    rwa [mulE vx vy] at this
  have h2 : RepM (U (mul T (mul (PW wy) (PW wx))))
      (t * (evalWord cStar wy * evalWord cStar wx)) := by
    have := hT.mul (hy.mul hx)
    rwa [mulE vy vx, mulE hvT (mulV vy vx)] at this
  rw [← e] at h2
  have := h1.unique h2
  refine ⟨evalWord cStar wx, evalWord cStar wy, ?_⟩
  rw [commutatorElement_def]
  calc evalWord cStar wx * evalWord cStar wy * (evalWord cStar wx)⁻¹ * (evalWord cStar wy)⁻¹
      = t * evalWord cStar wy * evalWord cStar wx * (evalWord cStar wx)⁻¹ * (evalWord cStar wy)⁻¹ := by
        rw [this]; group
    _ = t := by group

theorem comm_lift0 (wa wx wy : List Int)
    (h : Nat.beq (mul (PW wx) (PW wy)) (mul (PW wa) (mul (PW wy) (PW wx))) = true) :
    evalWord cStar wa ∈ commutatorSet J :=
  comm_of_check (repM_PW wa).1 (repM_PW wa).2 wx wy h

theorem comm_lift1 (wa wx wy : List Int)
    (h : Nat.beq (mul (PW wx) (PW wy)) (mul (mul (PW wa) A) (mul (PW wy) (PW wx))) = true) :
    evalWord cStar wa * lyz ∈ commutatorSet J := by
  obtain ⟨ha, va⟩ := repM_PW wa
  refine comm_of_check (T := mul (PW wa) A) ?_ (mulV va vA) wx wy h
  have := ha.mul repM_A
  rwa [mulE va vA] at this

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_1_0 :
    evalWord cStar [-11, -12, -9, -8, 6, 8, -5, 3, -7, 1, -3] ∈ commutatorSet J :=
  comm_lift0 [-11, -12, -9, -8, 6, 8, -5, 3, -7, 1, -3] [-12, -11, -10, 8, 5, 2] [-11, -12, -11, 7, 3, 7, 3, 1] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_1_1 :
    evalWord cStar [-11, -12, -9, -8, 6, 8, -5, 3, -7, 1, -3] * lyz ∈ commutatorSet J :=
  comm_lift1 [-11, -12, -9, -8, 6, 8, -5, 3, -7, 1, -3] [1, -4, -3, -6, 7, 8, 10, -12] [2, 4, -5, -5, 8, 11, -9, 12] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_2_0 :
    evalWord cStar [1, 1, 4, -5, -4, -4, -8, -6, 8, 9, 12, 11] ∈ commutatorSet J :=
  comm_lift0 [1, 1, 4, -5, -4, -4, -8, -6, 8, 9, 12, 11] [11, -7, 3, 7, -3, -1, -1] [12, -9, -8, 4, 4, -5, 6, 1, -3] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_2_1 :
    evalWord cStar [1, 1, 4, -5, -4, -4, -8, -6, 8, 9, 12, 11] * lyz ∈ commutatorSet J :=
  comm_lift1 [1, 1, 4, -5, -4, -4, -8, -6, 8, 9, 12, 11] [1, 1, -4, -4, -8, -6, 8, 9] [-1, -1, 2, 7, -1, 7, -8, 10, 11] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_3_0 :
    evalWord cStar [1, 1, 4, -5, -4, -4, -8, -6, 8, 9, 12] ∈ commutatorSet J :=
  comm_lift0 [1, 1, 4, -5, -4, -4, -8, -6, 8, 9, 12] [8, 10, 4, 4, 5, 6, 3, 4, -2] [-11, 9, -11, -3, 2] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_3_1 :
    evalWord cStar [1, 1, 4, -5, -4, -4, -8, -6, 8, 9, 12] * lyz ∈ commutatorSet J :=
  comm_lift1 [1, 1, 4, -5, -4, -4, -8, -6, 8, 9, 12] [-11, -12, -11, 8, -6, -7, 6, -3, -3] [2, -3, -3, -5, 6, -7, 6, 10, 12] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_4_0 :
    evalWord cStar [1, 1, 4, -5, -4, -4, -8, -6, 8, -11] ∈ commutatorSet J :=
  comm_lift0 [1, 1, 4, -5, -4, -4, -8, -6, 8, -11] [-11, -10, -9, -7, 6, -5, 6, -3, 1, 1] [3, 3, -6, 5, -7, 8] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_4_1 :
    evalWord cStar [1, 1, 4, -5, -4, -4, -8, -6, 8, -11] * lyz ∈ commutatorSet J :=
  comm_lift1 [1, 1, 4, -5, -4, -4, -8, -6, 8, -11] [2, 7, -3, 9, 11, 12] [-2, 5, 6, -7, -6, 8, 9, -12, -11] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_5_0 :
    evalWord cStar [12, -10, 8, 9, -6, -5, 3, 4, 1, -3] ∈ commutatorSet J :=
  comm_lift0 [12, -10, 8, 9, -6, -5, 3, 4, 1, -3] [3, -5, 2, 1, -2, -6, -6, 9, -12] [-7, -1, 7, -3, -5, 10] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_5_1 :
    evalWord cStar [12, -10, 8, 9, -6, -5, 3, 4, 1, -3] * lyz ∈ commutatorSet J :=
  comm_lift1 [12, -10, 8, 9, -6, -5, 3, 4, 1, -3] [3, -1, -3, -4, -4, -6, 8] [-3, -3, 5, 5, -7, -8, -6, 9, 12] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_6_0 :
    evalWord cStar [1, 1, 4, -5, -4, -4, -8, -6, 8] ∈ commutatorSet J :=
  comm_lift0 [1, 1, 4, -5, -4, -4, -8, -6, 8] [11, -12, -9, -7, 5, 3, -6, 1] [-12, 8, -7, 6, 5, -6, 3, -6, 1] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_6_1 :
    evalWord cStar [1, 1, 4, -5, -4, -4, -8, -6, 8] * lyz ∈ commutatorSet J :=
  comm_lift1 [1, 1, 4, -5, -4, -4, -8, -6, 8] [-2, 3, 3, -5, -6, 7, 9, 11, 12] [-9, -8, 6, 9, -7, 6, -3, -3, 2] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_7_0 :
    evalWord cStar [1, 1, 4, -5, -4, -4, -8, -6, 10, 12, -11] ∈ commutatorSet J :=
  comm_lift0 [1, 1, 4, -5, -4, -4, -8, -6, 10, 12, -11] [-4, -3, 7, 10, -11] [11, -9, 6, 6, 7, 3, 4, -1, -1] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_7_1 :
    evalWord cStar [1, 1, 4, -5, -4, -4, -8, -6, 10, 12, -11] * lyz ∈ commutatorSet J :=
  comm_lift1 [1, 1, 4, -5, -4, -4, -8, -6, 10, 12, -11] [-10, 3, 3, 1] [3, -1, -7, -3, -8, -6, -10, -8, 9, 10, -12] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_8_0 :
    evalWord cStar [12, -10, 8, 6, 6, -5, 3, -6, 1, -3] ∈ commutatorSet J :=
  comm_lift0 [12, -10, 8, 6, 6, -5, 3, -6, 1, -3] [9, -11, -6, -7, -5, -3, 1, 2] [-10, -9, 8, -6, -6, 4, 4, 5, 5, -3, 2] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_8_1 :
    evalWord cStar [12, -10, 8, 6, 6, -5, 3, -6, 1, -3] * lyz ∈ commutatorSet J :=
  comm_lift1 [12, -10, 8, 6, 6, -5, 3, -6, 1, -3] [11, -10, -8, 12, -6, 3, 3] [-2, 3, 5, 5, -7, -6, -8, 9, 10, 11] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_9_0 :
    evalWord cStar [1, 1, 4, -5, -4, -4, -8, -6, 10, 12] ∈ commutatorSet J :=
  comm_lift0 [1, 1, 4, -5, -4, -4, -8, -6, 10, 12] [-11, -10, 8, 9, 7, 7, -2] [-11, -12, -11, 8, -5, 6, -3, -3, -2] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_9_1 :
    evalWord cStar [1, 1, 4, -5, -4, -4, -8, -6, 10, 12] * lyz ∈ commutatorSet J :=
  comm_lift1 [1, 1, 4, -5, -4, -4, -8, -6, 10, 12] [11, 12, -9, -6, -6, 7, 7, -2] [2, 2, 7, -1, 5, -7, 6, -8, -11] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_10_0 :
    evalWord cStar [11, -12, -10, -8, -7, 3, 1, -3] ∈ commutatorSet J :=
  comm_lift0 [11, -12, -10, -8, -7, 3, 1, -3] [-12, 8, 9, -6, 7, -6, -5, 6, 3] [11, -12, -9, -8, 12, -6, 3, -7, -1] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_10_1 :
    evalWord cStar [11, -12, -10, -8, -7, 3, 1, -3] * lyz ∈ commutatorSet J :=
  comm_lift1 [11, -12, -10, -8, -7, 3, 1, -3] [-11, 12, 9, -11, -6, -1, -1] [11, 12, -10, -8, -6, -7, -4, -1] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_11_0 :
    evalWord cStar [-11, -12, -11, -9, 8, -7, 3, 1, -3] ∈ commutatorSet J :=
  comm_lift0 [-11, -12, -11, -9, 8, -7, 3, 1, -3] [-4, -3, -3, -7, -3, -8, 10, 12, 11] [-10, 8, 9, 7, 7, -5, -4, -2] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_11_1 :
    evalWord cStar [-11, -12, -11, -9, 8, -7, 3, 1, -3] * lyz ∈ commutatorSet J :=
  comm_lift1 [-11, -12, -11, -9, 8, -7, 3, 1, -3] [2, 7, -1, 5, -6, 7, 10, -12, -11] [2, 7, -3, -6, -5, 6, -7, -12] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_12_0 :
    evalWord cStar [-9, 8, 10, -7, 3, 1, -3] ∈ commutatorSet J :=
  comm_lift0 [-9, 8, 10, -7, 3, 1, -3] [12, -8, 12, 7, -5, 6, 2] [1, 1, -7, 8, 11, -9, 11] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_12_1 :
    evalWord cStar [-9, 8, 10, -7, 3, 1, -3] * lyz ∈ commutatorSet J :=
  comm_lift1 [-9, 8, 10, -7, 3, 1, -3] [12, -10, -9, 8, -6, 5, -1, -1] [-2, 3, -6, 5, -6, 7, 12, -11] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_13_0 :
    evalWord cStar [-12, -9, 8, 10, -7, 3, 1, -3] ∈ commutatorSet J :=
  comm_lift0 [-12, -9, 8, 10, -7, 3, 1, -3] [2, -6, -6, -10, -8, 10] [-9, -8, 6, 9, 7, -6, 3, 7, 1] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_13_1 :
    evalWord cStar [-12, -9, 8, 10, -7, 3, 1, -3] * lyz ∈ commutatorSet J :=
  comm_lift1 [-12, -9, 8, 10, -7, 3, 1, -3] [-2, -1, -6, -6, -9, -8, 11, 12] [-1, 3, -6, 5, -6, -6, 9, 10] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_14_0 :
    evalWord cStar [-11, -12, -9, 8, 9, -7, 3, 1, -3] ∈ commutatorSet J :=
  comm_lift0 [-11, -12, -9, 8, 9, -7, 3, 1, -3] [4, -6, 5, 9, 10, -12, 11] [-1, 4, 5, 5, 6, 6, -10, -8, 10] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_14_1 :
    evalWord cStar [-11, -12, -9, 8, 9, -7, 3, 1, -3] * lyz ∈ commutatorSet J :=
  comm_lift1 [-11, -12, -9, 8, 9, -7, 3, 1, -3] [-10, -9, 8, 7, 7, 5, 6, 2] [12, -10, -8, 6, 7, -5, 6, -3, 1, -3] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_15_0 :
    evalWord cStar [-12, -11, 9, -11, -8, 12, -7, 3, 1, -3] ∈ commutatorSet J :=
  comm_lift0 [-12, -11, 9, -11, -8, 12, -7, 3, 1, -3] [1, 3, 3, -5, -7, -8, 9, 12, 11] [-12, -10, 8, 9, -6, -7, 6, 3, -2, -1] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_15_1 :
    evalWord cStar [-12, -11, 9, -11, -8, 12, -7, 3, 1, -3] * lyz ∈ commutatorSet J :=
  comm_lift1 [-12, -11, 9, -11, -8, 12, -7, 3, 1, -3] [1, 2, -3, -3, -7, 11] [11, -12, -8, 6, 7, 7, -5, -3, 1, -3] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_16_0 :
    evalWord cStar [1, 1, 4, -5, -7, -6, -12, 8, 9, -12] ∈ commutatorSet J :=
  comm_lift0 [1, 1, 4, -5, -7, -6, -12, 8, 9, -12] [-2, -6, -5, 7, -6, 9, 12, 11] [-8, 6, 9, 7, -5, 3, 1, 7] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_16_1 :
    evalWord cStar [1, 1, 4, -5, -7, -6, -12, 8, 9, -12] * lyz ∈ commutatorSet J :=
  comm_lift1 [1, 1, 4, -5, -7, -6, -12, 8, 9, -12] [-1, -1, 3, -5, -7, -6, 11, -9] [12, -8, 12, 7, 7, -5, -5, 3, -6, -1] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_17_0 :
    evalWord cStar [1, 1, 4, -5, -7, -6, -12, 8, 9, 12] ∈ commutatorSet J :=
  comm_lift0 [1, 1, 4, -5, -7, -6, -12, 8, 9, 12] [-10, -9, 8, 3, 1, -3] [1, 2, 4, -6, 7, -6, 8, 11, 12, 11] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_17_1 :
    evalWord cStar [1, 1, 4, -5, -7, -6, -12, 8, 9, 12] * lyz ∈ commutatorSet J :=
  comm_lift1 [1, 1, 4, -5, -7, -6, -12, 8, 9, 12] [-10, -9, 8, 3, 1, -3] [1, 2, 4, -6, 7, -6, 8] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_18_0 :
    evalWord cStar [1, 1, 4, -5, -7, -6, -12, 8, 11] ∈ commutatorSet J :=
  comm_lift0 [1, 1, 4, -5, -7, -6, -12, 8, 11] [-1, -7, -7, 8, 10, 12, -11] [-7, -1, -3, -5, -5, -7, -6, -6, 8] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_18_1 :
    evalWord cStar [1, 1, 4, -5, -7, -6, -12, 8, 11] * lyz ∈ commutatorSet J :=
  comm_lift1 [1, 1, 4, -5, -7, -6, -12, 8, 11] [-1, -1, -4, -3, -5, -5, 7, 6, -11] [3, -1, 2, 1, -2, -10, -8, 11] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_19_0 :
    evalWord cStar [1, 1, 4, -5, -7, -6, 9, 10, 11] ∈ commutatorSet J :=
  comm_lift0 [1, 1, 4, -5, -7, -6, 9, 10, 11] [-11, -10, 8, 9, -6, -6, 5, 3, 4, -2] [8, 6, 8, -7, -5, 6, 1, -3] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_19_1 :
    evalWord cStar [1, 1, 4, -5, -7, -6, 9, 10, 11] * lyz ∈ commutatorSet J :=
  comm_lift1 [1, 1, 4, -5, -7, -6, 9, 10, 11] [11, 12, -7, 5, 6, 1, 7] [-12, -11, -10, 8, 6, 7, 7, 3, 4] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_20_0 :
    evalWord cStar [12, -8, 6, 8, -7, 6, 5, 6, -4, 1, -3] ∈ commutatorSet J :=
  comm_lift0 [12, -8, 6, 8, -7, 6, 5, 6, -4, 1, -3] [11, -10, 8, 10, 6, 6, -2] [-12, -11, 8, -6, -7, -3, -3, -2] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_20_1 :
    evalWord cStar [12, -8, 6, 8, -7, 6, 5, 6, -4, 1, -3] * lyz ∈ commutatorSet J :=
  comm_lift1 [12, -8, 6, 8, -7, 6, 5, 6, -4, 1, -3] [11, 12, -10, -8, 6, 7, 2] [12, -6, 7, -5, -5, 1, -3] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_21_0 :
    evalWord cStar [1, 1, 4, -6, 5, -6, 7, -9, -6, 8, 12, -11] ∈ commutatorSet J :=
  comm_lift0 [1, 1, 4, -6, 5, -6, 7, -9, -6, 8, 12, -11] [3, 3, -5, -7, -6, 9, -11] [-2, -4, -3, 6, -5, -7, 6, 8, 11] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_21_1 :
    evalWord cStar [1, 1, 4, -6, 5, -6, 7, -9, -6, 8, 12, -11] * lyz ∈ commutatorSet J :=
  comm_lift1 [1, 1, 4, -6, 5, -6, 7, -9, -6, 8, 12, -11] [3, 3, -5, -7, -6, 9, -11] [2, 4, -5, -6, 7, -8, 11, 12, -11] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_22_0 :
    evalWord cStar [1, 1, 4, -6, 5, -6, 7, -9, -6, 8, 12, 11] ∈ commutatorSet J :=
  comm_lift0 [1, 1, 4, -6, 5, -6, 7, -9, -6, 8, 12, 11] [-11, -10, -6, -7, 5, 3] [1, -6, 5, -6, -8, 11, -9, 11] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_22_1 :
    evalWord cStar [1, 1, 4, -6, 5, -6, 7, -9, -6, 8, 12, 11] * lyz ∈ commutatorSet J :=
  comm_lift1 [1, 1, 4, -6, 5, -6, 7, -9, -6, 8, 12, 11] [12, -10, 8, -7, 6, -5, 6, -3, -3, 1, 1] [7, -3, -5, -7, -9, -6, 12, -11] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_23_0 :
    evalWord cStar [11, -12, 8, 10, -6, -6, 5, 6, 1, -7, -2, 1, -3] ∈ commutatorSet J :=
  comm_lift0 [11, -12, 8, 10, -6, -6, 5, 6, 1, -7, -2, 1, -3] [-12, 8, 7, 7, -5, -3, 1, 2] [-7, -1, 7, -6, -6, 12, -11] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_23_1 :
    evalWord cStar [11, -12, 8, 10, -6, -6, 5, 6, 1, -7, -2, 1, -3] * lyz ∈ commutatorSet J :=
  comm_lift1 [11, -12, 8, 10, -6, -6, 5, 6, 1, -7, -2, 1, -3] [-8, 6, 9, 7, 3, 3, 1, 7] [-1, -4, -3, -6, -6, 8, -12] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_24_0 :
    evalWord cStar [1, 1, 4, -6, 5, -6, 7, 6, -10, -8, 12, -11] ∈ commutatorSet J :=
  comm_lift0 [1, 1, 4, -6, 5, -6, 7, 6, -10, -8, 12, -11] [-11, 12, -8, 5, -6, 3, 1, -3] [1, 6, -3, -5, -5, -7, -7, 8, 10, -11] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_24_1 :
    evalWord cStar [1, 1, 4, -6, 5, -6, 7, 6, -10, -8, 12, -11] * lyz ∈ commutatorSet J :=
  comm_lift1 [1, 1, 4, -6, 5, -6, 7, 6, -10, -8, 12, -11] [-11, 12, -9, -8, 6, 8, -7, 5, 6, 3, -7, 1, -3] [9, -11, -6, 4] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_25_0 :
    evalWord cStar [11, -10, -9, 6, -7, 6, 5, 6, 1, -7, -2, 1, -3] ∈ commutatorSet J :=
  comm_lift0 [11, -10, -9, 6, -7, 6, 5, 6, 1, -7, -2, 1, -3] [11, 8, 6, 7, 5, 5, 3, 1] [11, 8, 9, 1, -7, -2, 1] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_25_1 :
    evalWord cStar [11, -10, -9, 6, -7, 6, 5, 6, 1, -7, -2, 1, -3] * lyz ∈ commutatorSet J :=
  comm_lift1 [11, -10, -9, 6, -7, 6, 5, 6, 1, -7, -2, 1, -3] [-1, -3, -7, -3, -7, -7, -10, -8, 9] [-1, 3, 5, 7, -8, 9] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_26_0 :
    evalWord cStar [1, 1, 4, -6, 5, -4, -4, -8, -6, -9, -8, -12] ∈ commutatorSet J :=
  comm_lift0 [1, 1, 4, -6, 5, -4, -4, -8, -6, -9, -8, -12] [-11, 9, -11, 8, 7, 5, 6, 3, 3, -2, -1] [-2, 6, -3, 6, -5, 9, 10, -12] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_26_1 :
    evalWord cStar [1, 1, 4, -6, 5, -4, -4, -8, -6, -9, -8, -12] * lyz ∈ commutatorSet J :=
  comm_lift1 [1, 1, 4, -6, 5, -4, -4, -8, -6, -9, -8, -12] [-2, 4, 5, 5, 7, -6, -9, -8, -11] [1, 6, -3, -5, 11, -9] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_27_0 :
    evalWord cStar [-11, -10, 8, 7, -5, 6, -3, -3, 1, -3] ∈ commutatorSet J :=
  comm_lift0 [-11, -10, 8, 7, -5, 6, -3, -3, 1, -3] [11, 12, -8, 7, 7, 3, 7, 1] [1, -4, -4, -6, -6, 8, 9, 10, -12] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_27_1 :
    evalWord cStar [-11, -10, 8, 7, -5, 6, -3, -3, 1, -3] * lyz ∈ commutatorSet J :=
  comm_lift1 [-11, -10, 8, 7, -5, 6, -3, -3, 1, -3] [-2, -1, 7, -3, -5, 7, -10, -8, 10] [11, -8, -6, -6, -5, 3] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_28_0 :
    evalWord cStar [11, -9, 8, 10, -6, 7, -5, 6, -3, -3, 1, -3] ∈ commutatorSet J :=
  comm_lift0 [11, -9, 8, 10, -6, 7, -5, 6, -3, -3, 1, -3] [-1, -1, 7, -3, -6, 5, 7, -8, 10, -12, -11] [11, 8, 10, 7, 1, -3] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_28_1 :
    evalWord cStar [11, -9, 8, 10, -6, 7, -5, 6, -3, -3, 1, -3] * lyz ∈ commutatorSet J :=
  comm_lift1 [11, -9, 8, 10, -6, 7, -5, 6, -3, -3, 1, -3] [-3, -5, -4, -4, 6, 10, 12] [8, 10, -6, 7, 5, 6, -4, 1] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_29_0 :
    evalWord cStar [] ∈ commutatorSet J :=
  comm_lift0 [] [12, 9, -11, -8, 12, -6, -7, 6, 5, 3, -1] [] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_29_1 :
    evalWord cStar [] * lyz ∈ commutatorSet J :=
  comm_lift1 [] [-2, -4, -3, -5, 7, -6, -6, 8, 11, -9, 11, 12] [11, 9, -11, 8, -6] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_30_0 :
    evalWord cStar [-11, -10, -9, -8, 6, 9, 7, 5, 6, 3, -7, -2] ∈ commutatorSet J :=
  comm_lift0 [-11, -10, -9, -8, 6, 9, 7, 5, 6, 3, -7, -2] [2, 4, -6, 7, 6, 6, 9] [-11, -10, 6, 6, -4, 1, -3] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_30_1 :
    evalWord cStar [-11, -10, -9, -8, 6, 9, 7, 5, 6, 3, -7, -2] * lyz ∈ commutatorSet J :=
  comm_lift1 [-11, -10, -9, -8, 6, 9, 7, 5, 6, 3, -7, -2] [6, 8, -5, 6, -4, 1, -3] [-2, 3, 5, 8, 10, 12] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_31_0 :
    evalWord cStar [11, -8, 12, 6, 5, 3, 4, 1, 2] ∈ commutatorSet J :=
  comm_lift0 [11, -8, 12, 6, 5, 3, 4, 1, 2] [11, -12, -9, 8, -6, -5, -5, 3, -7, -2, -1] [11, -12, -8, 6, 7, 7, 3, 1, 2] (by decide +kernel)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wit_31_1 :
    evalWord cStar [11, -8, 12, 6, 5, 3, 4, 1, 2] * lyz ∈ commutatorSet J :=
  comm_lift1 [11, -8, 12, 6, 5, 3, 4, 1, 2] [-1, -1, 3, 3, 5, -6, 8, 9, 10] [4, -6, -5, -6, -6, 11, -9, 11] (by decide +kernel)

end CFSG.LeanEval.Ore.LyEven
