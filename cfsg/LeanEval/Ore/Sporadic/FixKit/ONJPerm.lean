module

public import LeanEval.Ore.Sporadic.FixKit.ONJGlue

public section

/-! # FixKit for `O'N`, `J`: linking letters to permutations

Combines the slice checks into the five link statements `linkA, linkU0, linkB, linkU1, linkNeg`, and
derives that `σ c x` equals the corpus table entry (`σ_val`), giving `σ_ga` etc.
-/

set_option maxRecDepth 100000

namespace FixKit.ONJ

open CFSG.KC.Enum CFSG.KS CFSG.KS.ON CertificateChecks.KernelSpor CFSG.Sporadic.Th CFSG.Sporadic.ON
  CFSG.KD.SporCovBase.ON

theorem linkA : ∀ s < 246, linkSl ONW.A R0 s = true :=
  linkAll (T := ONW.A) (Rn := R0) link0_0 link0_1 link0_2 link0_3 link0_4 link0_5
theorem linkU0 : ∀ s < 246, linkSl ONW.U0 R1 s = true :=
  linkAll (T := ONW.U0) (Rn := R1) link1_0 link1_1 link1_2 link1_3 link1_4 link1_5
theorem linkB : ∀ s < 246, linkSl ONW.B R2 s = true :=
  linkAll (T := ONW.B) (Rn := R2) link2_0 link2_1 link2_2 link2_3 link2_4 link2_5
theorem linkU1 : ∀ s < 246, linkSl ONW.U1 R3 s = true :=
  linkAll (T := ONW.U1) (Rn := R3) link3_0 link3_1 link3_2 link3_3 link3_4 link3_5
theorem linkNeg : ∀ s < 246, linkSl ONW2.NEG R4 s = true :=
  linkAll (T := ONW2.NEG) (Rn := R4) link4_0 link4_1 link4_2 link4_3 link4_4 link4_5

theorem σ_val {c : Nat} (hc : c < 5) {T : Nat → Nat} (hl : ∀ s < 246, linkSl T (R c) s = true)
    (x : Fin 245520) (hlt : tab T x.val < 2 ^ 18) : (σ c x : Nat) = tab T x.val := by
  have e1 := σ_apply hc x
  have e2 := linkPt (T := T) (Rn := R c) (x := x.val) hl x.isLt
  rw [e2] at hlt ⊢
  rw [e1]
  generalize R c >>> (32 * x.val) = v at *
  rw [← Nat.mod_mod_of_dvd v (show 2 ^ 18 ∣ 4294967296 by norm_num), Nat.mod_eq_of_lt hlt]

/-- the permutation of `Fin 245520` given by `ga` -/
theorem σ_ga : σ 0 = MulAction.toPerm (ga : J) := by
  ext x
  have hlt : tab ONW.A x.val < 2 ^ 18 := by
    rw [hA x.val x.isLt]; have := idx_lt ga x.isLt; omega
  have h := σ_val (c := 0) (by decide) (T := ONW.A) (by simpa [R] using linkA) x hlt
  have h2 : (σ 0 x : Nat) = ((ga • (⟨x.val, x.isLt⟩ : Fin 245520) : Fin 245520) : Nat) := by
    rw [h, hA x.val x.isLt, idx_of_lt ga x.isLt]
  exact h2

end FixKit.ONJ
