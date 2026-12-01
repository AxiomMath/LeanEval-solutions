module

public import LeanEval.Ore.Sporadic.Th.Cent5C10a
public import LeanEval.Ore.Sporadic.Th.Cent5C20a

/-!
# Th, classes `10a` and `20a`: element orders of `c5 * el5 u` (`u = 268`, `227`)

From `c5 * el5 u` being `c5`-power-rooted (`powOK`), `(c5 * el5 u)^m = 1` and `(c5 * el5 u)^k ≠ 1` (kernel).
-/

public section

namespace CFSG.LeanEval.Ore.Th5

open CFSG.Sporadic.Th CFSG.Sporadic.Bridge TauCeti CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.Th.Spec
  CFSG.KC.Th.Spec.FwdRel CFSG.KC.ThCent CFSG.KD CFSG.KD.ThCent CFSG.KD.ThCent.L CertificateChecks
  CertificateChecks.KernelThList CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThFive

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

set_option maxRecDepth 20000

theorem orderOf_c5_th : orderOf c5 = 5 := by
  obtain ⟨w, hw, -⟩ := exists_cent5_kernel
  obtain ⟨g, hg⟩ := exists_conj_c5 hw
  have hg' : g * w * g⁻¹ = c5 := hg
  rw [← hg']
  have := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective w
  simpa [MulAut.conj_apply, hw] using this

/-- `(c5 * el5 u)^m = 1` on packed matrices -/
@[expose] noncomputable def powOne (u m : ℕ) : Bool :=
  strictF (Zr u) fun Z => Nat.beq (powB ThS.c ThS.rm ThS.ONE Z m 6) ThS.ONE

/-- `(c5 * el5 u)^m ≠ 1` on packed matrices -/
@[expose] noncomputable def powNe (u m : ℕ) : Bool :=
  strictF (Zr u) fun Z => neB ThS.c ThS.rm ThS.ONE (powB ThS.c ThS.rm ThS.ONE Z m 6) ThS.ONE

theorem rep_pow_one (u m : ℕ) (hu : u < 3000) (hpow : powOne u m = true) (hm : m < 64) :
    (c5 * el5 u) ^ m = 1 := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  unfold powOne at hpow
  rw [strictF_eq] at hpow
  apply mat_inj
  rw [mat_pow, mat_rep u hu, ← pkMat_powB hk _ _ 6 (by omega), Nat.eq_of_beq_eq_true hpow,
    pkMat_one hk]
  rfl

theorem rep_pow_ne (u m : ℕ) (hu : u < 3000) (hpow : powNe u m = true) (hm : m < 64) :
    (c5 * el5 u) ^ m ≠ 1 := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  unfold powNe at hpow
  rw [strictF_eq] at hpow
  intro e
  have e' := congrArg (fun g : J => 𝕄 g) e
  simp only [mat_pow, mat_rep u hu] at e'
  rw [← pkMat_powB hk _ _ 6 (by omega)] at e'
  have h1 : (𝕄 (1 : J)) = pkMat ThS.ONE := (pkMat_one hk).symm
  rw [h1] at e'
  exact neB_sound hk hpow e'

theorem orderOf_rep (u n : ℕ) (hu : u < 3000) (hn : n < 64) (hn0 : 0 < n) (h1 : powOne u n = true)
    (hall : ∀ r, r.Prime → r ∣ n → powNe u (n / r) = true) :
    orderOf (c5 * el5 u) = n := by
  refine orderOf_eq_of_pow_and_pow_div_prime hn0 (rep_pow_one u n hu h1 hn) ?_
  intro r hr hrd
  exact rep_pow_ne u _ hu (hall r hr hrd) (by have := Nat.div_le_self n r; omega)

end CFSG.LeanEval.Ore.Th5
