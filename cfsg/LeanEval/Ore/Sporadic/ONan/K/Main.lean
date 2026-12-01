module

public import LeanEval.Ore.Sporadic.ONan.K.Assemble
public import LeanEval.Ore.Sporadic.ONan.K.H.Words
public import LeanEval.Ore.Sporadic.CertKitFast.ClassSum

/-!
# O'Nan: complete class certificate of `H = L3(7):2`, the stabiliser of the line `line0`

`onan_H_classes`: there are 25 pairwise non-conjugate non-identity elements `r k` of
`H = MulAction.stabilizer J line0` (`J` the O'Nan group in `GL₁₅₄(𝔽₃)`, acting on the corpus's
122760 lines), given by explicit words `hWord k` in `ga, gb` (`gw` evaluates a word, letter `0 = ga`,
letter `≥ 1 = gb`), with `|C_H(r k)| ≤ hCen k` and `1 + ∑ |H| / hCen k ≥ |H|` (so, with the
identity class, the classes are all of those of `H`, and the bounds are equalities).
`onan_H_cover`: every element of `H` is `1` or conjugate to some `r k`.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.ONK

open CFSG.LeanEval.Ore.CertKitFast CFSG.LeanEval.Ore.CertKitFast.ONan.K.H CFSG.Sporadic.ON

/-- the `ga, gb`-word of the `k`-th representative -/
@[expose] def hWord (k : ℕ) : List ℕ := expand wAd wBd (repWords.getD k [])

/-- the centraliser orders (upper bounds) of the 25 non-identity classes -/
@[expose] def hCen : List ℕ :=
  [1344, 32, 32, 32, 16, 16, 16, 16, 672, 16, 19, 19, 19, 72, 24, 12, 672, 12, 1372, 28, 28, 28,
    98, 14, 49]

theorem Nk_eq : ∀ k < 25, data.Nk k = hCen.getD k 0 := by decide +kernel

theorem onan_H_classes : ∃ r : Fin 25 → MulAction.stabilizer J line0,
    (∀ k, ((r k : MulAction.stabilizer J line0) : J) = gw (hWord k)) ∧ (∀ k, r k ≠ 1) ∧
      (∀ k, Nat.card (Subgroup.centralizer ({r k} : Set (MulAction.stabilizer J line0))) ≤
        hCen.getD k 0) ∧
      (∀ j k, j ≠ k → ¬ IsConj (r j) (r k)) ∧
      3753792 ≤ 1 + ∑ k : Fin 25, 3753792 / hCen.getD k 0 := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := link data Pom BEd (fun x σ => Iff.rfl)
    ptsOK_true injOK_true tabA_true tabB_true actA_true actB_true rootA_true rootB_true
    bOK_true sOK_true eOKA_true eOKB_true pOKA_true pOKB_true
    (by decide) decompOK_true labInvOK_true coverOK_true TsOK_true fxOK_true repWords repOK_all
    sumOK_true classOK_all pairOK_all card_stabilizer_line0 rfl
  refine ⟨r, h1, h2, fun k => ?_, h4, ?_⟩
  · have := h3 k
    rwa [Nk_eq k k.2] at this
  · have : ∑ k : Fin 25, 3753792 / data.Nk k = ∑ k : Fin 25, 3753792 / hCen.getD k 0 :=
      Finset.sum_congr rfl fun k _ => by rw [Nk_eq k k.2]
    rw [← this]; exact h5

/-- **Completeness**: every element of `H` is `1` or conjugate (in `H`) to some `r k`
(so the centraliser bounds are equalities). -/
theorem onan_H_cover : ∃ r : Fin 25 → MulAction.stabilizer J line0,
    (∀ k, ((r k : MulAction.stabilizer J line0) : J) = gw (hWord k)) ∧
      (∀ x : MulAction.stabilizer J line0, x = 1 ∨ ∃ k, IsConj (r k) x) := by
  classical
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := onan_H_classes
  haveI : Fintype (MulAction.stabilizer J line0) := Fintype.ofFinite _
  have hc : Fintype.card (MulAction.stabilizer J line0) = 3753792 := by
    rw [← Nat.card_eq_fintype_card]; exact card_stabilizer_line0
  have hcover := class_cover_fast r (fun k => hCen.getD k 0) h2 h3 h4 (by
    rw [hc]; exact h5)
  exact ⟨r, h1, hcover⟩

end CFSG.LeanEval.Ore.ONK
