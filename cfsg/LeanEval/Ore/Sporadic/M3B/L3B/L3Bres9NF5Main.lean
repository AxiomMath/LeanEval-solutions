module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5D1
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Hy
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Dred
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Cov0
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Cov1
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Cov2
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Cov3
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Cov4

/-!
# `pair_cover_data` from the finite-data leaves (task; `BLUEPRINT-H9even.md` §7)

Reduction skeleton (all steps by conjugation, `pairHyp_conj`/`pairConcl_conj`):

* `A = 1`: the second alternative (`cubeQ_one`).
* `D = 1`, `A ≠ 1`: `A` is conjugate into `P̄` (`exists_conj_Pbar`) and then to `Wg (wRt t)`
  (`pbar_conj`); `t = 2` is free (excluded by `hr`), `t = 0, 1` are the leaves
  `pairReduced_D1_t0/1`.
* `D ≠ 1`: `y = D^(2^(e-1))` is an involution with `mfix y = 8`, hence conjugate to the fixed
  `y1` (`hcls8_of`); then `A ∈ C(y1)` is conjugate to one of `repA k` (leaf `exists_conj_Hrep`),
  then `D` to one of `repD i` (leaf `exists_conj_repD`), and the five leaves `pairReduced_repI`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix
open UPure

theorem tbM_antisymm : (tbM : Matrix (Fin 12) (Fin 12) (ZMod 3)).transpose = -tbM := by
  decide +kernel

theorem cubeQ_one (b : Fin 12 → ZMod 3) :
    cubeQ ((1 : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) b = 0 := by
  unfold cubeQ
  rw [Units.val_one, Matrix.vecMul_one]
  have h : (b ᵥ* tbM) ⬝ᵥ b = -((b ᵥ* tbM) ⬝ᵥ b) := by
    calc (b ᵥ* tbM) ⬝ᵥ b = (tbM.transpose *ᵥ b) ⬝ᵥ b := by rw [Matrix.mulVec_transpose]
      _ = -((tbM *ᵥ b) ⬝ᵥ b) := by rw [tbM_antisymm, Matrix.neg_mulVec, neg_dotProduct]
      _ = -(b ⬝ᵥ (tbM *ᵥ b)) := by rw [dotProduct_comm]
      _ = _ := by rw [Matrix.dotProduct_mulVec]
  have h2 : (2 : ZMod 3) * ((b ᵥ* tbM) ⬝ᵥ b) = 0 := by
    rw [two_mul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by decide)

theorem mfix_one' : mfix (1 : GL (Fin 12) (ZMod 3)) = 12 := by
  unfold mfix
  have : fixS (Matrix.GeneralLinearGroup.toLin (1 : GL (Fin 12) (ZMod 3)) :
      (Fin 12 → ZMod 3) →ₗ[ZMod 3] (Fin 12 → ZMod 3)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    rw [mem_fixS_toLin]
    simp
  rw [this]
  simp

/-- conjugation closure of `PairReduced`. -/
theorem PairReduced.of_conj {A D : GL (Fin 12) (ZMod 3)} {e : ℕ} (c : GL (Fin 12) (ZMod 3))
    (hc : c ∈ rhoH0.range) (h : PairReduced (c * A * c⁻¹) (c * D * c⁻¹) e) : PairReduced A D e :=
  fun _ _ hh => pairConcl_conj c hc (h _ _ (pairHyp_conj c hc hh))

theorem hcard3_rho : (Nat.card rhoH0.range).factorization 3 = 7 := by
  rw [CFSG.LeanEval.Ore.M3B.card_rhoH0_range]
  have e : 2 * 448345497600 = 3 ^ 7 * 410009600 := by norm_num
  rw [e, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

/-- the case `D = 1`, `A ≠ 1`. -/
theorem pairReduced_D1 {A : GL (Fin 12) (ZMod 3)} (hA : A ∈ rhoH0.range) (hA3 : A ^ 3 = 1)
    (hA1 : A ≠ 1) (hr : Matrix.rank (((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) ^ 2) ≠ 4)
    (e : ℕ) : PairReduced A 1 e := by
  have hgens := CFSG.LeanEval.Ore.M3B.gen_mem_range
  have h1 : CFSG.LeanEval.Ore.M3B.gen1 ∈ rhoH0.range := hgens _ (by simp)
  have h2 : CFSG.LeanEval.Ore.M3B.gen2 ∈ rhoH0.range := hgens _ (by simp)
  have h3 : CFSG.LeanEval.Ore.M3B.gen3 ∈ rhoH0.range := hgens _ (by simp)
  have hk : orderOf A = 3 ^ 1 := by rw [pow_one]; exact orderOf_eq_prime hA3 hA1
  obtain ⟨C, hC, hCP⟩ := exists_conj_Pbar A hA 1 hk hcard3_rho
  have hP3 : (C⁻¹ * A * C) ^ 3 = 1 := by
    have := conj_pow (a := C⁻¹) (b := A) (i := 3)
    simpa [hA3] using this
  have hP1 : C⁻¹ * A * C ≠ 1 := by
    intro h
    apply hA1
    have := congrArg (fun y => C * y * C⁻¹) h
    simpa [mul_assoc] using this
  obtain ⟨Q, hQ, t, ht, hxQ⟩ := CFSG.LeanEval.Ore.M3B.N3.pbar_conj h1 h2 h3 _ hCP hP3 hP1
  have hcQ : (C * Q)⁻¹ ∈ rhoH0.range := rhoH0.range.inv_mem (rhoH0.range.mul_mem hC hQ)
  have hconj : (C * Q)⁻¹ * A * (C * Q) =
      CFSG.LeanEval.Ore.M3B.N3.Wg (CFSG.LeanEval.Ore.M3B.N3.wRt t) := by
    have : A = (C * Q) * CFSG.LeanEval.Ore.M3B.N3.Wg (CFSG.LeanEval.Ore.M3B.N3.wRt t) *
        (C * Q)⁻¹ := by
      calc A = C * (C⁻¹ * A * C) * C⁻¹ := by group
        _ = _ := by rw [hxQ]; group
    rw [this]; group
  apply PairReduced.of_conj _ hcQ
  rw [inv_inv, hconj, mul_one, inv_mul_cancel]
  interval_cases t
  · exact pairReduced_D1_t0 e
  · exact pairReduced_D1_t1 e
  · exfalso
    apply hr
    have h4 := rank_sq_conj A (C * Q)
    rw [← h4, hconj]
    exact wRt2_rank

/-- the involution `y` with `mfix y = 8` is conjugate to `y1`. -/
theorem exists_conj_y1 (y : GL (Fin 12) (ZMod 3)) (hy : y ∈ rhoH0.range) (hyy : y * y = 1)
    (hy8 : mfix y = 8) : ∃ h ∈ rhoH0.range, h * y * h⁻¹ = y1 := by
  obtain ⟨hy1, hy1y, hy18⟩ := y1_props
  have hB := bridge_holds
  have hu := coe_rho_uH0 hB
  have ho : ∀ z : GL (Fin 12) (ZMod 3), z * z = 1 → mfix z = 8 → orderOf z = 2 := by
    intro z hz hz8
    refine orderOf_eq_prime (by rw [sq]; exact hz) ?_
    intro h1
    rw [h1, mfix_one'] at hz8
    omega
  obtain ⟨h, hh, hyh⟩ := hcls8_of _ hu y hy (ho y hyy hy8) hy8
  obtain ⟨h', hh', hyh'⟩ := hcls8_of _ hu y1 hy1 (ho y1 hy1y hy18) hy18
  refine ⟨h' * h⁻¹, rhoH0.range.mul_mem hh' (rhoH0.range.inv_mem hh), ?_⟩
  rw [hyh, hyh']
  group

/-- the case `D ≠ 1`, `A ≠ 1`. -/
theorem pairReduced_Dne {A D : GL (Fin 12) (ZMod 3)} (hA : A ∈ rhoH0.range)
    (hD : D ∈ rhoH0.range) (hAD : A * D = D * A) (hA3 : A ^ 3 = 1) (hA1 : A ≠ 1) (e : ℕ)
    (hDe : D ^ 2 ^ e = 1) (hD1 : D ≠ 1) (hres : mfix (D ^ 2 ^ (e - 1)) = 8) :
    PairReduced A D e := by
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0; exact absurd (by simpa using hDe) hD1
    · exact h0
  -- step 1: conjugate `y = D^(2^(e-1))` to `y1`
  have hyy : D ^ 2 ^ (e - 1) * D ^ 2 ^ (e - 1) = 1 := by
    rw [← pow_add, ← two_mul, ← pow_succ']
    rw [show e - 1 + 1 = e by omega]; exact hDe
  obtain ⟨h0, hh0, hyh0⟩ := exists_conj_y1 _ (pow_mem hD _) hyy hres
  apply PairReduced.of_conj h0 hh0
  have hy0 : (h0 * D * h0⁻¹) ^ 2 ^ (e - 1) = y1 := by
    rw [conj_pow]; exact hyh0
  have hA0 : h0 * A * h0⁻¹ ∈ rhoH0.range := by
    refine rhoH0.range.mul_mem (rhoH0.range.mul_mem hh0 hA) (rhoH0.range.inv_mem hh0)
  have hD0 : h0 * D * h0⁻¹ ∈ rhoH0.range := by
    refine rhoH0.range.mul_mem (rhoH0.range.mul_mem hh0 hD) (rhoH0.range.inv_mem hh0)
  have hAD0 : (h0 * A * h0⁻¹) * (h0 * D * h0⁻¹) = (h0 * D * h0⁻¹) * (h0 * A * h0⁻¹) := by
    calc _ = h0 * (A * D) * h0⁻¹ := by group
      _ = h0 * (D * A) * h0⁻¹ := by rw [hAD]
      _ = _ := by group
  have hA30 : (h0 * A * h0⁻¹) ^ 3 = 1 := by
    rw [conj_pow, hA3]; group
  have hA10 : h0 * A * h0⁻¹ ≠ 1 := by
    intro h; apply hA1
    have := congrArg (fun x => h0⁻¹ * x * h0) h
    simpa [mul_assoc] using this
  have hD10 : h0 * D * h0⁻¹ ≠ 1 := by
    intro h; apply hD1
    have := congrArg (fun x => h0⁻¹ * x * h0) h
    simpa [mul_assoc] using this
  have hDe0 : (h0 * D * h0⁻¹) ^ 2 ^ e = 1 := by rw [conj_pow, hDe]; group
  generalize h0 * A * h0⁻¹ = A0 at *
  generalize h0 * D * h0⁻¹ = D0 at *
  -- step 2: conjugate `A0` to a representative `repA k` inside `C(y1)`
  have hAy : A0 * y1 = y1 * A0 := by
    rw [← hy0]; exact (Commute.pow_right (show Commute A0 D0 from hAD0) _).eq
  obtain ⟨c1, hc1, hc1y, k, hk, hc1A⟩ := exists_conj_Hrep A0 hA0 hA30 hA10 hAy
  apply PairReduced.of_conj c1 hc1
  rw [hc1A]
  have hD1' : c1 * D0 * c1⁻¹ ∈ rhoH0.range :=
    rhoH0.range.mul_mem (rhoH0.range.mul_mem hc1 hD0) (rhoH0.range.inv_mem hc1)
  have hDA1 : (c1 * D0 * c1⁻¹) * repA k = repA k * (c1 * D0 * c1⁻¹) := by
    rw [← hc1A]
    calc _ = c1 * (D0 * A0) * c1⁻¹ := by group
      _ = c1 * (A0 * D0) * c1⁻¹ := by rw [hAD0]
      _ = _ := by group
  have hy1' : (c1 * D0 * c1⁻¹) ^ 2 ^ (e - 1) = y1 := by
    rw [conj_pow, hy0]
    calc c1 * y1 * c1⁻¹ = y1 * c1 * c1⁻¹ := by rw [hc1y]
      _ = y1 := by group
  have hD1'' : c1 * D0 * c1⁻¹ ≠ 1 := by
    intro h; apply hD10
    have := congrArg (fun x => c1⁻¹ * x * c1) h
    simpa [mul_assoc] using this
  have hDe1 : (c1 * D0 * c1⁻¹) ^ 2 ^ e = 1 := by rw [conj_pow, hDe0]; group
  generalize c1 * D0 * c1⁻¹ = D1 at *
  -- step 3: conjugate `D1` to a representative `repD i` inside `C(repA k)`
  obtain ⟨c2, hc2, hc2A, i, hi, hik, hc2D⟩ :=
    exists_conj_repD k hk D1 hD1' hDA1 e hDe1 hy1' hD1''
  apply PairReduced.of_conj c2 hc2
  rw [hc2D]
  have hA2 : c2 * repA k * c2⁻¹ = repA (kOf i) := by
    rw [hik, hc2A]; group
  rw [hA2]
  interval_cases i
  · exact pairReduced_rep0 e
  · exact pairReduced_rep1 e
  · exact pairReduced_rep2 e
  · exact pairReduced_rep3 e
  · exact pairReduced_rep4 e

/-- **`pair_cover_data`** (`L3Bres9NF4.lean`) from the finite-data leaves. -/
theorem pair_cover_data_main (A D : GL (Fin 12) (ZMod 3)) (e : ℕ) (b3 b2 : Fin 12 → ZMod 3)
    (h : PairHyp A D e b3 b2) : PairConcl A D b3 b2 := by
  by_cases hA1 : A = 1
  · subst hA1
    unfold PairConcl
    right
    refine ⟨?_, cubeQ_one b3⟩
    simp
  obtain ⟨hA, hD, hAD, hA3, hr, hDe, hres, -⟩ := id h
  have key : PairReduced A D e := by
    by_cases hD1 : D = 1
    · subst hD1; exact pairReduced_D1 hA hA3 hA1 hr e
    · exact pairReduced_Dne hA hD hAD hA3 hA1 e hDe hD1 (hres.resolve_left hD1)
  exact key b3 b2 h

end CFSG.LeanEval.Ore.M
