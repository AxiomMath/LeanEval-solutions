module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedWord
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedOrder
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedTheta
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedElimData
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedElim
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedPsi
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedSubst
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Basic

/-! # The elimination word of the derivative system (NS12 Prop `thm`, bijection `Ψ`, Claim 1)

`twDeriv σ a y t` is rewritten, via the bijection `Ψ₀ = (x|_C, deriv|_{K'}, deriv|_{I∖t})`, as the
value of a single balanced word `U` in the free coordinates, whose colour type is a subsequence of
`L_n` (Claim 1). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm KeyThm.QSS

variable {S : Type u} [Group S] {I : Type u} [Fintype I] [DecidableEq I]

/-- **Elimination word** (NS12 §"Proof of Prop `thm`": Lemma `L2`/`Θ`, bijection `Ψ`, equations
(S(i,j)), (S(j)), words `U_1,…,U_n`, Claim 1).  `r` is the rank function of the ordering lemma.
There is a bijection `Ψ₀` from `(Fin L → I → S)` to the free coordinates `Var → S` (the values of
`y` at the cycle representatives `C` and of the derivatives at `K' = K ∖ {(i(j),j)}`) together with
the derivative at `s ≠ t` (the parameters), and a balanced word `U` in these coordinates and
parameters, with `twDeriv σ a y t = ev U`, whose colour type (colour of `(i,j)` = `i`, only
the `K'`-variables are coloured) is a subsequence of `L_n`, `n = |I|`, and which contains at least
`n + 2D` coloured variables (there are `|K'| = Ln - ∑ cyc - (n-1) ≥ n + 2D + 1`). -/
theorem ordered_system_word (D : ℕ) (L : ℕ) (σ : Fin L → Equiv.Perm I) (a : Fin L → I → MulAut S)
    (r : I → ℕ) (hr : Function.Injective r) (t : I) (hrt : ∀ s, r t ≤ r s)
    (hlow : ∀ s, s ≠ t → ∃ j, r (σ j s) < r s ∨ r ((σ j)⁻¹ s) < r s)
    (hcyc : 2 * Fintype.card I + ∑ j, cycCount (σ j) + 2 * D ≤ L * Fintype.card I) :
    ∃ (Var : Type u) (_ : Finite Var) (χ : Var → Option ℕ)
      (U : Word (Var ⊕ {s : I // s ≠ t}) (MulAut S))
      (Ψ₀ : (Fin L → I → S) ≃ (Var → S) × ({s : I // s ≠ t} → S)),
      (∀ j c, χ j = some c → c < L) ∧
      (∀ y s, (Ψ₀ y).2 s = twDeriv σ a y s) ∧
      (∀ y, twDeriv σ a y t = Word.ev (Sum.elim (Ψ₀ y).1 (Ψ₀ y).2) U) ∧
      U.Balanced ∧ (colType χ U).Sublist (seqL L (Fintype.card I)) ∧
      Fintype.card I + 2 * D ≤ Nat.card {j : Var // (χ j).isSome ∧ U.Occ j} := by
  classical
  obtain ⟨E⟩ := exists_elimData (by rcases Nat.eq_zero_or_pos L with h | h <;> [(subst h; simp at hcyc; have := Fintype.card_pos_iff.2 ⟨t⟩; omega); exact h]) σ a r hr t hrt hlow
  obtain ⟨U, hval, hF, hT, hcol⟩ := exists_elim_word E
  -- the renaming `φ : Var ⊕ P → Fin L × I ⊕ P`
  let φ : E.Var ⊕ {s : I // s ≠ t} → Fin L × I ⊕ {s : I // s ≠ t} :=
    Sum.map Subtype.val id
  have hφ : Function.Injective φ :=
    Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩
  have hU : ∀ l ∈ U, l.nm ∈ Set.range φ := by
    intro l hl
    rcases hn : l.nm with q | s
    · by_cases hsp : E.Sp q
      · exfalso
        have hpos : 0 < U.cnt (Sum.inl q) l.neg := by
          simp only [Word.cnt, List.countP_pos_iff]
          exact ⟨l, hl, by simp [hn]⟩
        have h0 := hF q.1 q.2
        have h1 := hT q.1 q.2
        simp only [Prod.mk.eta, hsp, if_true] at h0 h1
        cases hneg : l.neg
        · rw [hneg, h0] at hpos; omega
        · rw [hneg, h1] at hpos; omega
      · exact ⟨Sum.inl ⟨q, hsp⟩, by simp [φ]⟩
    · exact ⟨Sum.inr s, by simp [φ]⟩
  obtain ⟨U', hU'⟩ := Word.exists_rename φ U hU
  have hΨ := psi0_bijective E
  refine ⟨E.Var, inferInstance, fun v => E.col v.1, U', Equiv.ofBijective _ hΨ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v c hc
    simp only [ElimData.col] at hc
    split_ifs at hc
    simp only [Option.some.injEq] at hc
    omega
  · intro y s; rfl
  · intro y
    rw [← hval y, ← hU', Word.ev_rename]
    congr 1
    funext x
    rcases x with v | s <;> rfl
  · intro v
    have h1 := Word.cnt_rename φ hφ U' (Sum.inl v) false
    have h2 := Word.cnt_rename φ hφ U' (Sum.inl v) true
    rw [hU'] at h1 h2
    have e1 := hF v.1.1 v.1.2
    have e2 := hT v.1.1 v.1.2
    simp only [Prod.mk.eta, v.2, if_false] at e1 e2
    simp only [φ, Sum.map_inl] at h1 h2
    rw [e1] at h1
    rw [e2] at h2
    omega
  · have := colLetters_rename (Subtype.val : E.Var → Fin L × I) (id : {s : I // s ≠ t} → _)
      E.col U'
    have h2 : φ = Sum.map (Subtype.val : E.Var → Fin L × I) id := rfl
    rw [← h2, hU'] at this
    show (contractNeg (colLetters (E.col ∘ Subtype.val) U')).Sublist _
    rw [← this]
    exact hcol
  · refine le_trans (E.card_nonrep_var D hcyc) ?_
    have hocc : ∀ v : E.Var, U'.Occ v := by
      intro v
      have h1 := Word.cnt_rename φ hφ U' (Sum.inl v) false
      rw [hU'] at h1
      have e1 := hF v.1.1 v.1.2
      simp only [Prod.mk.eta, v.2, if_false, φ, Sum.map_inl] at h1 e1
      rw [e1] at h1
      have hpos : 0 < U'.cnt (Sum.inl v) false := by omega
      simp only [Word.cnt, List.countP_pos_iff] at hpos
      obtain ⟨l, hl, hl2⟩ := hpos
      exact ⟨l, hl, by simp at hl2; exact hl2.1⟩
    exact Nat.card_le_card_of_injective
      (fun v => (⟨v.1, v.2, hocc v.1⟩ : {j : E.Var // (E.col j.1).isSome ∧ U'.Occ j}))
      (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))

end NikolovSegal.RelComm
