module

public import LeanEval.Ore.Lie.TwistedE6.G.FourInverters
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3GL16K
public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelBridge
public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelMem

/-!
# ²E₆(4), node 0: the concrete source `fSrc ∈ SU₆(θ)`

`fSrc = diag(B, J₃ (B^*)⁻¹ J₃)` (the Levi element `levG θ B` of the PSU Siegel cell) with `B` the order-21
companion matrix `B16` of `x³ + ωx² + 1` transported along a ring isomorphism `GF16 ≃+* k`,
viewed in `SU6 θ` through the bridge `su6EquivSUn`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.ExcResidue CFSG.LeanEval.Ore.SUn Matrix
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- a ring isomorphism `GF16 ≃+* k` -/
@[expose] def e16 (hk : Nat.card k = 16) : GF16 ≃+* k := (GF16.ringcard k hk).some

theorem two_eq_zero_of_e16 (hk : Nat.card k = 16) : (2 : k) = 0 := by
  have h : (2 : GF16) = 0 := by decide +kernel
  have := map_ofNat (e16 hk) 2
  rw [h, map_zero] at this
  exact this.symm ▸ rfl

/-- `B16` over `k`, as an element of `GL₃(k)` -/
@[expose] def B16GL (e : GF16 ≃+* k) : GL (Fin 3) k :=
  ⟨B16K e, B16iK e, by
    have := congrArg (Matrix.map · e) B16_mul.1
    simpa [B16K, B16iK, Matrix.map_mul, Matrix.map_one] using this, by
    have := congrArg (Matrix.map · e) B16_mul.2
    simpa [B16K, B16iK, Matrix.map_mul, Matrix.map_one] using this⟩

theorem det_B16K (e : GF16 ≃+* k) : (B16K e).det = 1 := by
  have h := RingHom.map_det e.toRingHom B16
  rw [B16_det, map_one] at h
  exact h.symm

variable (hk : Nat.card k = 16)

include hk in
theorem levB_mem_SUn (hFr : ∀ c, θ c = c ^ 4) :
    levG θ (B16GL (e16 hk)) ∈ SUn θ 6 := by
  haveI : CharP k 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (two_eq_zero_of_e16 hk)
  classical
  haveI : Fintype k := Fintype.ofFinite k
  have hθθ : ∀ c, θ (θ c) = c := by
    intro c
    rw [hFr, hFr, ← pow_mul]
    have h16 : Fintype.card k = 16 := by rw [← Nat.card_eq_fintype_card]; exact hk
    have := FiniteField.pow_card c
    rw [h16] at this
    simpa using this
  rw [levG_mem_SUn_iff θ hθθ]
  have : ((B16GL (e16 hk) : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k).det = 1 := det_B16K (e16 hk)
  rw [this, map_one]

/-- **The source** `fSrc = diag(B, J₃ (B^*)⁻¹ J₃) ∈ SU6 θ` -/
@[expose] def fSrc (hFr : ∀ c, θ c = c ^ 4) : SU6 θ :=
  (su6EquivSUn (two_eq_zero_of_e16 hk)).symm ⟨levG θ (B16GL (e16 hk)), levB_mem_SUn hk hFr⟩

theorem su6Equiv_fSrc (hFr : ∀ c, θ c = c ^ 4) :
    su6EquivSUn (two_eq_zero_of_e16 hk) (fSrc hk hFr) =
      ⟨levG θ (B16GL (e16 hk)), levB_mem_SUn hk hFr⟩ := by
  simp [fSrc]

set_option maxRecDepth 1000000 in
/-- `B16` satisfies its characteristic polynomial `x³ + ωx² + 1`, `ω = x² + x` -/
theorem B16_charpoly : B16 * B16 * B16 + GF16.ofN 6 • (B16 * B16) + 1 = 0 := by
  unfold B16; decide +kernel

set_option maxRecDepth 1000000 in
theorem B16_order21 : B16 ^ 21 = 1 ∧ B16 ^ 7 ≠ 1 ∧ B16 ^ 3 ≠ 1 := by
  unfold B16; decide +kernel

end CFSG.LeanEval.Ore.TwistedE6Core
