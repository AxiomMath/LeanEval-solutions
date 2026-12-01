module

public import CFSG.Monster.B.Final.SeedUnit
public import CFSG.Certificates.Kernel.BabyMonster.RegRun
public import Certificates.Kernel.BabyMonster.Seeds
public import LeanEval.Ore.Sporadic.B.P7K.RkInvF
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenElems

/-!
# P7T: initial registers for the register programs of the `P7T`/`P7W*` packages

Registers `1, 2 = bA₁, bA₂`, `3..7 = sThree, sFour, fSeven, uOne, uTwo`, `8 = xSeven`,
`12, 13, 14 = fSeven⁻¹, uOne⁻¹, uTwo⁻¹`; all others are `1`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7T

open CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Monster.B.Primes.Native CFSG.Blueprint
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven CFSG.LeanEval.Ore.P7K CFSG.KC.BM

/-- the initial registers -/
@[expose] noncomputable def p7Init : ℕ → NativeSporadic.B := fun i =>
  if i = 1 then bA₁ else if i = 2 then bA₂ else if i = 3 then gl 0 else if i = 4 then gl 1 else
  if i = 5 then gl 2 else if i = 6 then gl 3 else if i = 7 then gl 4 else if i = 8 then xSeven else
  if i = 12 then gl 7 else if i = 13 then gl 8 else if i = 14 then gl 9 else 1

/-- Register programs certified by `RegsOK` act on the matrices as claimed. -/
theorem bMat_regs_of_regsOK {prog : List Ins} {regs : List ℕ} {tgt : List (List ℕ)}
    (h : Reg.RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2), (3, some SevenLocal.s3),
      (4, some SevenLocal.s4), (5, some SevenLocal.f), (6, some SevenLocal.u1),
      (7, some SevenLocal.u2), (8, some Seven.x), (12, some P7R.fi), (13, some P7R.u1i),
      (14, some P7R.u2i)] true regs tgt) :
    ∀ k < regs.length, bMat (prog.foldl insStepG p7Init (regs.getD k 0)) =
      stripMat (tgt.getD k []) := by
  intro k hk
  refine h bMat p7Init ?_ ?_ k hk
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [p7Init, bMat_bA₁] using CertificateChecks.KernelBM.genA₁_eq_stripMat
    · simpa [p7Init, bMat_bA₂] using CertificateChecks.KernelBM.genA₂_eq_stripMat
    · simpa [p7Init] using bMat_gl0
    · simpa [p7Init] using bMat_gl1
    · simpa [p7Init] using bMat_gl2
    · simpa [p7Init] using bMat_gl3
    · simpa [p7Init] using bMat_gl4
    · simpa [p7Init] using bMat_xSeven
    · simpa [p7Init] using bMat_gl7
    · simpa [p7Init] using bMat_gl8
    · simpa [p7Init] using bMat_gl9
  · intro _ r hr
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hr
    simp [p7Init, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.2.2.2.2]

end CFSG.LeanEval.Ore.P7T
