module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.MinIndex
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.T1APR.LS.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.DLiftFactor

/-!
# Weak minimal index bound for all groups of Lie type (sorry-free)

From the weak Landazuri–Seitz bound `T1.lieQuasirandomWeak` (the absolute profinite rigidity development's overlay, vendored in
`Inputs/T1APR/`: a quasisimple `S` with `S/Z ≅ d.Group` is `m`-quasirandom with
`q^((r+1)/10) ≤ 10 m`) and `LieC.le_index_of_isQuasirandom` we get, for every proper subgroup
`H < S`, the natural-number bound `q^(r+1) ≤ [S : H]^50`.

This replaces the strong Landazuri–Seitz bound `T1.landazuriSeitz` (`q^r/2`, still sorried in
`Inputs/T1/`) for the minimal-index inputs of the Mann–Shalev count: all that is needed there is
a polynomial lower bound `[S : H] ≥ q^{(r+1)/C}`.
-/

@[expose] public section

namespace NikolovSegal.MS

universe u

open NikolovSegal.T1 (untwistedRank)

/-- Arithmetic core: `x ≤ 10 t` and `2 ≤ t` give `x ≤ t^5`. -/
theorem le_pow_five_of_le_ten_mul {x : ℝ} {t : ℕ} (hx : x ≤ 10 * t) (ht : 2 ≤ t) :
    x ≤ (t : ℝ) ^ 5 := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have h4 : (10 : ℝ) ≤ (t : ℝ) ^ 4 := by
    have : (2 : ℝ) ^ 4 ≤ (t : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) ht' 4
    norm_num at this; linarith
  calc x ≤ 10 * t := hx
    _ ≤ (t : ℝ) ^ 4 * t := by
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (t : ℝ) ^ 5 := by ring

/-- **Weak minimal index of groups of Lie type.**  If `S` is quasisimple with `S/Z(S) ≅ d.Group`
(field order `q`, untwisted rank `r`) then every proper subgroup `H` of `S` satisfies
`q^(r+1) ≤ [S : H]^50`. -/
theorem minIndex_lie_pow (d : TauCeti.ValidLieTypeIndex) {S : Type u} [Group S] [Finite S]
    (hS : NikolovSegal.KeyThm.IsQuasisimple S) (e : S ⧸ Subgroup.center S ≃* d.Group)
    (H : Subgroup S) (hH : H ≠ ⊤) :
    d.1.fieldOrder ^ (untwistedRank d.1 + 1) ≤ H.index ^ 50 := by
  obtain ⟨m, hm, hmq⟩ := NikolovSegal.KeyThm.T1.lieQuasirandomWeak d S hS e
  have hmi : m ≤ H.index := NikolovSegal.MS.LieC.le_index_of_isQuasirandom hm hH
  have h2 : 2 ≤ H.index := by
    have := Subgroup.one_lt_index_of_ne_top hH
    omega
  set q : ℝ := (d.fieldOrder : ℝ)
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hle : q ^ (((untwistedRank d.1 : ℝ) + 1) / 10) ≤ 10 * (H.index : ℝ) := by
    refine hmq.trans ?_
    have : (m : ℝ) ≤ H.index := by exact_mod_cast hmi
    linarith
  have h5 := le_pow_five_of_le_ten_mul hle h2
  have h10 : (q ^ (((untwistedRank d.1 : ℝ) + 1) / 10)) ^ (10 : ℕ) ≤
      ((H.index : ℝ) ^ 5) ^ (10 : ℕ) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hq0 _) h5 10
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, ← pow_mul] at h10
  have hexp : ((untwistedRank d.1 : ℝ) + 1) / 10 * ((10 : ℕ) : ℝ) =
      ((untwistedRank d.1 + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast] at h10
  have : ((d.1.fieldOrder ^ (untwistedRank d.1 + 1) : ℕ) : ℝ) ≤ ((H.index ^ 50 : ℕ) : ℝ) := by
    push_cast
    exact h10
  exact_mod_cast this

/-- `minIndex_lie_pow` for a non-abelian simple group `S ≅ d.Group`. -/
theorem minIndex_lie_pow_simple (d : TauCeti.ValidLieTypeIndex) {S : Type u} [Group S] [Finite S]
    [IsSimpleGroup S] (hnab : ¬ IsMulCommutative S) (e : S ≃* d.Group)
    (H : Subgroup S) (hH : H ≠ ⊤) :
    d.1.fieldOrder ^ (untwistedRank d.1 + 1) ≤ H.index ^ 50 := by
  have hcen : Subgroup.center S = ⊥ := by
    rcases (inferInstance : (Subgroup.center S).Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exact absurd ⟨⟨fun a a' => (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top a) a').symm⟩⟩
        hnab
  exact minIndex_lie_pow d (NikolovSegal.RelComm.isQuasisimple_of_simple hnab)
    ((QuotientGroup.quotientMulEquivOfEq hcen).trans ((QuotientGroup.quotientBot).trans e)) H hH

/-- A finite nontrivial group has a minimal index of proper subgroups: some `m ≥ 2` is the index
of a proper subgroup and bounds all indices of proper subgroups from below. -/
theorem exists_minIndex (S : Type u) [Group S] [Finite S] [Nontrivial S] :
    ∃ H₀ : Subgroup S, H₀ ≠ ⊤ ∧ ∀ H : Subgroup S, H ≠ ⊤ → H₀.index ≤ H.index := by
  classical
  have hne : ∃ n, ∃ H : Subgroup S, H ≠ ⊤ ∧ H.index = n := ⟨_, ⊥, bot_ne_top, rfl⟩
  obtain ⟨H₀, hH₀, hidx⟩ := Nat.find_spec hne
  refine ⟨H₀, hH₀, fun H hH => ?_⟩
  rw [hidx]
  exact Nat.find_min' hne ⟨H, hH, rfl⟩

/-- **Uniform weak minimal index** for a non-abelian simple `S ≅ d.Group`: there is `m ≥ 2`
bounding the indices of all proper subgroups from below with `q^(r+1) ≤ m^50`.  This is the
form consumed by `LieC.classBoundT_of_linearModel` and `classBoundT_of_classBoundConst`. -/
theorem exists_uniform_minIndex_lie (d : TauCeti.ValidLieTypeIndex) {S : Type u} [Group S]
    [Finite S] [IsSimpleGroup S] (hnab : ¬ IsMulCommutative S) (e : S ≃* d.Group) :
    ∃ m : ℕ, 2 ≤ m ∧ (∀ H : Subgroup S, H ≠ ⊤ → m ≤ H.index) ∧
      d.1.fieldOrder ^ (untwistedRank d.1 + 1) ≤ m ^ 50 := by
  obtain ⟨H₀, hH₀, hmin⟩ := exists_minIndex S
  refine ⟨H₀.index, ?_, hmin, minIndex_lie_pow_simple d hnab e H₀ hH₀⟩
  have := Subgroup.one_lt_index_of_ne_top hH₀
  omega

end NikolovSegal.MS
