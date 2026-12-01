module

public import LeanEval.Ore.Sporadic.FixKit.ONJPerm
public import LeanEval.Ore.Sporadic.FixKit.ONJNeg

public section

/-! # FixKit for `O'N`, `J`: the letter permutations

Identifies the permutations `σ c` of `Fin 245520` read off the packed tables with the action of
`ga`, `ga⁻¹`, `gb`, `gb⁻¹` (`σ_0 … σ_3`) and with negation (`σ_4 = negP`), and hence the product of
a word in letters (`letterJ`) with the image of the corresponding group element (`prod_σ`).
-/

set_option maxRecDepth 100000

namespace FixKit.ONJ

open CFSG.KC.Enum CFSG.KS CFSG.KS.ON CertificateChecks.KernelSpor CFSG.Sporadic.Th CFSG.Sporadic.ON
  CFSG.KD.SporCovBase.ON Finset

/-- letters of words in `J`: `0 = ga`, `1 = ga⁻¹`, `2 = gb`, `3 = gb⁻¹` (others: `1`) -/
@[expose] noncomputable def letterJ : Nat → J
  | 0 => ga
  | 1 => ga⁻¹
  | 2 => gb
  | 3 => gb⁻¹
  | _ => 1

theorem σ_eq_toPerm {c : Nat} (hc : c < 5) {T : Nat → Nat} (hl : ∀ s < 246, linkSl T (R c) s = true)
    {g : J} (hg : ∀ x < 245520, tab T x = idx 245520 g x) : σ c = MulAction.toPerm g := by
  ext x
  have hlt : tab T x.val < 2 ^ 18 := by
    rw [hg x.val x.isLt]; have := idx_lt g x.isLt; omega
  have h := σ_val hc hl x hlt
  have h2 : (σ c x : Nat) = ((g • (⟨x.val, x.isLt⟩ : Fin 245520) : Fin 245520) : Nat) := by
    rw [h, hg x.val x.isLt, idx_of_lt g x.isLt]
  exact h2

theorem σ_0 : σ 0 = MulAction.toPerm (ga : J) := σ_eq_toPerm (by decide) (T := ONW.A) (by simpa [R] using linkA) hA
theorem σ_1 : σ 1 = MulAction.toPerm (ga⁻¹ : J) := σ_eq_toPerm (by decide) (T := ONW.U0) (by simpa [R] using linkU0) hAi
theorem σ_2 : σ 2 = MulAction.toPerm (gb : J) := σ_eq_toPerm (by decide) (T := ONW.B) (by simpa [R] using linkB) hB
theorem σ_3 : σ 3 = MulAction.toPerm (gb⁻¹ : J) := σ_eq_toPerm (by decide) (T := ONW.U1) (by simpa [R] using linkU1) hBi

/-- the negation of the vectors as a permutation of `Fin 245520` -/
@[expose] noncomputable def negP : Equiv.Perm (Fin 245520) := ⟨negF, negF, negF_negF, negF_negF⟩

theorem σ_4 : σ 4 = negP := by
  ext x
  have hlt : tab ONW2.NEG x.val < 2 ^ 18 := by
    rw [← CertificateChecks.KernelSpor.ON2.negT_tab x.isLt]
    have h1 := (CFSG.Sporadic.ON.neg_parts x.val x.isLt).1
    have e : Native.ap negT x.val = Native.ap (Native.negTable (Native.orbitData ())
      CFSG.Sporadic.ON.Kernel.posOrb) x.val := rfl
    have hn : Native.nPts = 245520 := rfl
    rw [e, hn] at h1
    omega
  have h := σ_val (c := 4) (by decide) (T := ONW2.NEG) (by simpa [R] using linkNeg) x hlt
  rw [h, ← CertificateChecks.KernelSpor.ON2.negT_tab x.isLt]
  rfl

theorem σ_letter {l : Nat} (hl : l < 4) :
    σ l = MulAction.toPermHom J (Fin 245520) (letterJ l) := by
  match l, hl with
  | 0, _ => exact σ_0 | 1, _ => exact σ_1 | 2, _ => exact σ_2 | 3, _ => exact σ_3

theorem prod_σ {w : List Nat} (hw : ∀ l ∈ w, l < 4) :
    (w.map σ).prod = MulAction.toPermHom J (Fin 245520) ((w.map letterJ).prod : J) := by
  induction w with
  | nil => rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, map_one]
  | cons l w ih =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    rw [σ_letter (hw l List.mem_cons_self), ih (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl'))]

end FixKit.ONJ
