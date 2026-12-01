module

public import LeanEval.FiveTransitive.LieCEvenEmb

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.DX

open CFSG.Open MulAction Matrix Module CFSG.Applications.LeanEval.FiveTransitive.SL2

/-- A faithful action of `SL₂(L)`, `L` finite of characteristic `2`, has an orbit of size at least `|L|`. -/
theorem card_ge_of_sl2 {L : Type} [Field L] [Fintype L] (hchar : ringChar L = 2)
    {X : Type} [Finite X] (ψ : Matrix.SpecialLinearGroup (Fin 2) L →* Equiv.Perm X)
    (hψ : Function.Injective ψ) : Fintype.card L ≤ Nat.card X := by
  classical
  letI : MulAction (Matrix.SpecialLinearGroup (Fin 2) L) X := MulAction.compHom X ψ
  obtain ⟨x, hx⟩ : ∃ x : X, stabilizer (Matrix.SpecialLinearGroup (Fin 2) L) x ≠ ⊤ := by
    by_contra hcon
    push Not at hcon
    have h1 : ψ (tU 1) = ψ 1 := by
      ext x
      have := hcon x
      have hmem : tU (1 : L) ∈ stabilizer (Matrix.SpecialLinearGroup (Fin 2) L) x := by
        rw [this]; trivial
      have := MulAction.mem_stabilizer_iff.mp hmem
      calc ψ (tU 1) x = tU 1 • x := rfl
        _ = x := this
        _ = ψ 1 x := by simp
    have h2 := hψ h1
    have h3 := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) L => (g : Matrix (Fin 2) (Fin 2) L) 0 1) h2
    simp [tU] at h3
  have h1 := sl2_index_ge_even hchar _ hx
  rw [MulAction.index_stabilizer] at h1
  refine h1.trans ?_
  calc _ ≤ _ := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = Nat.card X := Set.ncard_univ X


theorem scalar_gram_eq_one {K : Type} [Field K] (n : ℕ) (hn : 1 ≤ n) (h2 : (2 : K) = 0) (u : Kˣ)
    (h : (Matrix.GeneralLinearGroup.scalar (Fin n ⊕ Fin n) u : GL (Fin n ⊕ Fin n) K).val ᵀ * Jsp n K *
      (Matrix.GeneralLinearGroup.scalar (Fin n ⊕ Fin n) u : GL (Fin n ⊕ Fin n) K).val = Jsp n K) :
    Matrix.GeneralLinearGroup.scalar (Fin n ⊕ Fin n) u = 1 := by
  have h1 := congrFun (congrFun h (Sum.inl ⟨0, hn⟩)) (Sum.inr ⟨0, hn⟩)
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_transpose, Jsp,
    Matrix.fromBlocks, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply] at h1
  have hu : (u : K) = 1 := by
    have h3 : ((u : K) - 1) ^ 2 = 0 := by linear_combination h1 - ((u : K) - 1) * h2
    exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp h3)
  have : u = 1 := Units.ext hu
  rw [this, map_one]


/-- **`SL₂(q^n) ≤ Sp(2n, q)` orbit bound.** A faithful action of `G ≅ PSp(2n, 2^f)` on a finite set has
at least `(2^f)^n` points. -/
theorem psp_card_ge {G : Type} [Group G] {n f : ℕ} (hmodel : StatedClassicalModel G .PSp n 2 f)
    {X : Type} [Finite X] (ρ : G →* Equiv.Perm X) (hρ : Function.Injective ρ) :
    (2 ^ f) ^ n ≤ Nat.card X := by
  classical
  obtain ⟨hadm, K, _, hfin, hK, ⟨e⟩⟩ := hmodel
  have hn : 1 ≤ n := by have := hadm.2.2.1; omega
  letI : Fintype K := Fintype.ofFinite K
  have hKc : Fintype.card K = 2 ^ f := by rw [← Nat.card_eq_fintype_card]; exact hK
  have hchar := ringChar_two_of_card hKc
  haveI hc2 : CharP K 2 := hchar ▸ (ringChar.charP K)
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2K : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  haveI : NeZero n := ⟨by omega⟩
  let L := FiniteField.Extension K 2 n
  haveI : Finite L := inferInstance
  letI : Fintype L := Fintype.ofFinite L
  have hrank : finrank K L = n := FiniteField.finrank_extension K 2 n
  have hLc : Fintype.card L = (2 ^ f) ^ n := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension K 2 n, hK]
  have hLchar : ringChar L = 2 := ringChar_two_of_card (f := f * n) (by rw [hLc, pow_mul])
  have hSp : ∀ γ, LamL (K := K) hrank γ ∈ StatedSp n K := fun γ =>
    Subgroup.subset_closure (LamL_gram hrank γ)
  let Λ' : Matrix.SpecialLinearGroup (Fin 2) L →* ↥(StatedSp n K) := (LamL hrank).codRestrict _ hSp
  let Θ : Matrix.SpecialLinearGroup (Fin 2) L →* G :=
    e.symm.toMonoidHom.comp ((QuotientGroup.mk' ((StatedScalars (Fin n ⊕ Fin n) K).subgroupOf
      (StatedSp n K))).comp Λ')
  have hΘ : Function.Injective Θ := by
    rw [injective_iff_map_eq_one]
    intro γ hγ
    have h1 : QuotientGroup.mk' ((StatedScalars (Fin n ⊕ Fin n) K).subgroupOf (StatedSp n K)) (Λ' γ) = 1 := by
      have := congrArg e hγ
      simpa [Θ] using this
    have h2' := (QuotientGroup.eq_one_iff _).mp h1
    have h3 : (LamL hrank γ : GL (Fin n ⊕ Fin n) K) ∈ StatedScalars (Fin n ⊕ Fin n) K :=
      Subgroup.mem_subgroupOf.mp h2'
    obtain ⟨u, hu⟩ := h3
    have hg := LamL_gram hrank γ
    rw [← hu] at hg
    have h4 := scalar_gram_eq_one n hn h2K u hg
    rw [h4] at hu
    exact LamL_injective hrank (hu.symm.trans (map_one _).symm)
  have := card_ge_of_sl2 hLchar (ρ.comp Θ) (hρ.comp hΘ)
  rw [hLc] at this
  exact this

end CFSG.Applications.LeanEval.FiveTransitive.DX
