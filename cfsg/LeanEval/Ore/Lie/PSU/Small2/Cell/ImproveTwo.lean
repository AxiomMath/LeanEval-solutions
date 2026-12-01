module

public import LeanEval.Ore.Lie.PSU.Small2.Cell.Improve
public import LeanEval.Ore.Lie.PSU.Small2.Cell.ImproveTwoMoves
public import LeanEval.Ore.Lie.PSU.Small2.Defs

/-!
# Making the Levi part nonscalar for `q = 2` (piece C1c)

If `l = a • 1` is scalar then `X` or `Y` is nonzero (else `g` is central).  Conjugation by a
`radU` element `u` (or a `radV` element) with `U = J R` (`V = R J`), `R` Hermitian, replaces `l` by
`a (1 + UEY)` (resp. `(1 - XEV) a`); `herm_core` gives `R` with this nonscalar and the corner
invertible.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2

open Matrix CFSG.LeanEval.Ore.SUn.Cell

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

theorem field_two_facts {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hK : Nat.card K = q ^ 2) (hq : q = 2) :
    (2 : K) = 0 ∧ (∀ x, σ x = x → x = 0 ∨ x = 1) ∧ ∀ a : K, a ≠ 0 → a ^ 3 = 1 := by
  subst hq
  have hK4 : Nat.card K = 4 := by simpa using hK
  haveI := Fintype.ofFinite K
  have h4 : (4 : K) = 0 := by
    have h := card_nsmul_eq_zero' (G := K) (x := (1 : K))
    rw [hK4, nsmul_one] at h
    exact_mod_cast h
  have h2 : (2 : K) = 0 := mul_self_eq_zero.1 (by linear_combination h4)
  refine ⟨h2, fun x hx => ?_, fun a ha => ?_⟩
  · rw [hσq] at hx
    have : x * (x - 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  · have h := FiniteField.pow_card a
    rw [Fintype.card_eq_nat_card, hK4] at h
    have : a * (a ^ 3 - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ha
    · exact sub_eq_zero.1 h

theorem improve_two {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : q = 2) (hm : 2 ≤ m)
    {x z : GL (Fin (m + m)) K} {l : GL (Fin m) K}
    (hx : x ∈ radU σ m) (hz : z ∈ radV σ m) (hg : x * levElt σ m l * z ∈ SUn σ (m + m))
    (hnc : ∀ a : K, ((x * levElt σ m l * z : GL (Fin (m + m)) K) :
      Matrix (Fin (m + m)) (Fin (m + m)) K) ≠ a • 1)
    (hr : (((x * levElt σ m l * z : GL (Fin (m + m)) K) :
      Matrix (Fin (m + m)) (Fin (m + m)) K) - 1).rank ≠ 1) :
    ReachGood σ m (x * levElt σ m l * z) := by
  obtain ⟨h2, hfix, hcube⟩ := field_two_facts hσq hK hq
  by_cases hl : NonScal l
  · exact ⟨1, (SUn σ (m + m)).one_mem, x, hx, z, hz, l, hl, by simp⟩
  unfold NonScal at hl
  push Not at hl
  obtain ⟨a, hla⟩ := hl
  have ha0 : a ≠ 0 := scalar_ne_zero (by omega) hla
  obtain ⟨X, hXs, hX⟩ := hx
  obtain ⟨Y, hYs, hY⟩ := hz
  -- `X` and `Y` are not both zero
  have hXY : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hX0, hY0⟩ := hcon
    apply hnc a
    apply (rr K m).injective
    have hli : ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = a⁻¹ • 1 := by
      have h1 : (l : Matrix (Fin m) (Fin m) K) * ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
        rw [← Units.val_mul]; simp
      rw [hla, Matrix.smul_mul, Matrix.one_mul] at h1
      calc _ = a⁻¹ • (a • ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) := by
            rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
        _ = _ := by rw [h1]
    have hσa : σ a⁻¹ = a := by
      rw [hσq, hq]
      have := hcube a ha0
      field_simp
      linear_combination -this
    have hD : Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m =
        a • (1 : Matrix (Fin m) (Fin m) K) := by
      rw [hli, adjM_smul, adjM_one, hσa, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Jm_mul_Jm]
    rw [rr_xlz l hX hY, hX0, hY0, xLz_eq, hD, hla, map_smul, map_one]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  have hgm : ∀ {u : GL (Fin (m + m)) K}, u ∈ SUn σ (m + m) →
      ReachGood σ m (u * (x * levElt σ m l * z) * u⁻¹) → ReachGood σ m (x * levElt σ m l * z) :=
    fun hu h => reach_conj hu h
  by_cases hY0 : Y = 0
  · -- `X ≠ 0`: a `radV` conjugation
    have hX0 : X ≠ 0 := by tauto
    obtain ⟨V, E, hV, hE1, hE2, hns⟩ := exists_V_good hσ h2 hfix hm hXs hX0
    obtain ⟨w, hw, hwV⟩ := exists_radV V hV
    obtain ⟨x', hx', z', hz', l', hl', hxb, hzb, hl''⟩ :=
      conjW_even hσ l hX hY hwV (radV_le_SUn hσ hw) hg hE1 hE2
    refine reach_conj (radV_le_SUn hσ hw) ⟨1, (SUn σ (m + m)).one_mem, x', hx', z', hz', l', ?_,
      by simpa using hl'⟩
    unfold NonScal
    rw [hl'', hla, mul_smul_comm, Matrix.mul_one]
    exact smul_nonscalar ha0 hns
  · obtain ⟨U, E, hU, hE1, hE2, hns⟩ := exists_U_good hσ h2 hfix hm hYs hY0
    obtain ⟨u, hu, huU⟩ := exists_radU U hU
    obtain ⟨x', hx', z', hz', l', hl', hxb, hzb, hl''⟩ :=
      conjU_even hσ l hX hY huU (radU_le_SUn hσ hu) hg hE1 hE2
    refine reach_conj (radU_le_SUn hσ hu) ⟨1, (SUn σ (m + m)).one_mem, x', hx', z', hz', l', ?_,
      by simpa using hl'⟩
    unfold NonScal
    rw [hl'', hla, smul_mul_assoc, Matrix.one_mul]
    exact smul_nonscalar ha0 hns

end CFSG.LeanEval.Ore.SUn.Small2
