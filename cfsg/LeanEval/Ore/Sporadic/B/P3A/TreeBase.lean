module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.Primes.Glue
public import LeanEval.Ore.Sporadic.B.Primes.Comm
public import LeanEval.Ore.Sporadic.B.P3A.GWords
public import LeanEval.Ore.Sporadic.B.P3A.TreeBaseC0
public import LeanEval.Ore.Sporadic.B.P3A.TreeBaseW
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts

/-!
# Base facts for the tree words in `gC = regS 110`, `gD = regS 161`

Replaces the (unbuildable) `GG0F` prefix: `gC`, `gD`, their inverses, and the letter map `LCD`.
-/

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

@[expose] noncomputable def gC : CFSG.Blueprint.NativeSporadic.B := regS 110
@[expose] noncomputable def gD : CFSG.Blueprint.NativeSporadic.B := regS 161

theorem vC : bMat gC = stripMat GC := regsPre_bMat.2.1
theorem vD : bMat gD = stripMat GD := regsPre_bMat.2.2

theorem vCI : bMat gC⁻¹ = stripMat CI :=
  map_inv_eq_of_mul_eq_one bMat gC (by rw [vC]; exact one1 wf_GC wf_CI (by bm_strips4 CFSG.KC.BM.P3A.c_CI 69))
theorem vDI : bMat gD⁻¹ = stripMat DI :=
  map_inv_eq_of_mul_eq_one bMat gD (by rw [vD]; exact one1 wf_GD wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_DI 69))

@[expose] noncomputable def LCD : ℕ × Bool → Matrix (Fin 4370) (Fin 4370) (ZMod 2) := fun l =>
  if l.2 then (if l.1 = 0 then stripMat GC else stripMat GD) else (if l.1 = 0 then stripMat CI else stripMat DI)

theorem hLCD : ∀ l : ℕ × Bool, bMat (if l.2 then img2 gC gD l.1 else (img2 gC gD l.1)⁻¹) = LCD l := by
  rintro ⟨i, s⟩
  by_cases hi : i = 0 <;> cases s <;> simp [LCD, img2, hi, vC, vD, vCI, vDI]

theorem a1_sq : stripMat CFSG.KC.BM.Seeds.A1 * stripMat CFSG.KC.BM.Seeds.A1 = 1 :=
  one1 CFSG.KC.BM.Seeds.wf_A1 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_A1A1 69)

theorem cancel_A1 {X Y : Matrix (Fin 4370) (Fin 4370) (ZMod 2)}
    (h : X * stripMat CFSG.KC.BM.Seeds.A1 = Y * stripMat CFSG.KC.BM.Seeds.A1) : X = Y := by
  have := congrArg (· * stripMat CFSG.KC.BM.Seeds.A1) h
  simpa [mul_assoc, a1_sq] using this

end CFSG.LeanEval.Ore.P3AG
