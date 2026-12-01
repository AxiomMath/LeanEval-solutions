module

public import LeanEval.Ore.Sporadic.Fi23.Facts
public import LeanEval.Ore.Sporadic.CertKitBig.Path

/-!
# Fi23 × CertKitBig: the path data of the Schreier transversals

`tev i k x` evaluates `τ_{i,k}(x)` pointwise by walking the parent pointers `PARJ i` to the root and
applying the letters `LL (LABJ i ·)` on the way back (`tauP_succ`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi23 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.Perm.Native CFSG.KD.Fi23K CFSG.KC.Fi23K CFSG.Sporadic.Fi23.Native CFSG.KS.PEnum

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- fuelled pointwise evaluation of the path to node `k` of tree `i` -/
@[expose] def tevF (i : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, k, x => if k = 0 then x else LL (r32 (LABJ i) k) (tevF i f (r32 (PARJ i) k) x)

/-- `τ_{i,k}(x)` -/
@[expose] def tev (i k x : ℕ) : ℕ := tevF i k k x

/-- The fuel-bounded transversal evaluator `tevF` agrees with the action of the corresponding transversal element. -/
theorem tevF_eq {i : ℕ} (hi : i < 6) :
    ∀ f k : ℕ, k < CNT i → k ≤ f → ∀ (x : ℕ) (hx : x < 31671),
      tevF i f k x = app (tauP i k) x := by
  intro f
  induction f with
  | zero =>
    intro k hk hkf x hx
    obtain rfl : k = 0 := by omega
    simp [tevF, tauP_zero, app, hx]
  | succ f ih =>
    intro k hk hkf x hx
    by_cases hk0 : k = 0
    · subst hk0
      simp [tevF, tauP_zero, app, hx]
    · have hk0' : 0 < k := Nat.pos_of_ne_zero hk0
      have hp := (par_data hi hk hk0').1
      have hpk : r32 (PARJ i) k < CNT i := by omega
      simp only [tevF, hk0, if_false]
      rw [ih _ hpk (by omega) x hx]
      have hlt : app (tauP i (r32 (PARJ i) k)) x < 31671 := app_lt _ hx
      have := tauP_succ hi hk hk0' ⟨x, hx⟩
      simp only [app, hx, dif_pos] at this ⊢
      rw [this]

/-- fuelled pointwise evaluation of `τ_{i,k}⁻¹` -/
@[expose] def tinvF (i : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, k, x =>
    if k = 0 then x else tinvF i f (r32 (PARJ i) k) (LL (invL (r32 (LABJ i) k)) x)

/-- Fuel-bounded evaluation of the inverse of the `k`-th transversal element at level `i` on the point `x`. -/
@[expose] def tinv (i k x : ℕ) : ℕ := tinvF i k k x

/-- Evaluating the inverse letter `invL l` is the action of the inverse of the generator permutation. -/
theorem LL_inv {l : ℕ} (hl : l < 24) {x : ℕ} (hx : x < 31671) :
    LL (invL l) x = app ((ρ (pairG gs l))⁻¹) x := by
  have h24 : invL l < 24 := invL_lt (s := 24) (by norm_num) hl
  have := rho_letter h24 x hx
  rw [pairG_invL, map_inv] at this
  simp only [app, hx, dif_pos]
  exact this.symm

/-- The inverse evaluator `tinvF` agrees with the action of the inverse of the corresponding transversal element. -/
theorem tinvF_eq {i : ℕ} (hi : i < 6) :
    ∀ f k : ℕ, k < CNT i → k ≤ f → ∀ (x : ℕ) (hx : x < 31671),
      tinvF i f k x = app (tauP i k)⁻¹ x := by
  intro f
  induction f with
  | zero =>
    intro k hk hkf x hx
    obtain rfl : k = 0 := by omega
    simp [tinvF, tauP_zero, app, hx]
  | succ f ih =>
    intro k hk hkf x hx
    by_cases hk0 : k = 0
    · subst hk0
      simp [tinvF, tauP_zero, app, hx]
    · have hk0' : 0 < k := Nat.pos_of_ne_zero hk0
      obtain ⟨hp, hlab, -⟩ := par_data hi hk hk0'
      have hpk : r32 (PARJ i) k < CNT i := by omega
      have hx' : LL (invL (r32 (LABJ i) k)) x < 31671 := by
        rw [LL_inv hlab hx]; exact app_lt _ hx
      simp only [tinvF, hk0, if_false]
      rw [ih _ hpk (by omega) _ hx', LL_inv hlab hx]
      rw [tauP_succ_mul hi hk hk0', mul_inv_rev, app_mul]

/-- Path data for the Fi23 model (levels `i < 6`). -/
@[expose] def fi23Path : PathData 31671 6 Gp where
  cnt := CNT
  τ := tauP
  tev := tev
  tinv := tinv
  τ_mem := fun i hi k hk => tauP_mem hi hk
  tev_eq := fun i hi k hk p hp => tevF_eq hi k k hk le_rfl p hp
  tinv_eq := fun i hi k hk p hp => tinvF_eq hi k k hk le_rfl p hp

/-- Every element of `Gp` fixing the first `i` points has the same image of `i` as some transversal element `fi23Path.τ i k` that fixes the first `i` points. -/
theorem fi23_cover_raw : ∀ i < 6, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
    ∃ k < fi23Path.cnt i, (∀ j < i, app (fi23Path.τ i k) j = j) ∧
      app (fi23Path.τ i k) i = app x i := by
  intro i hi x hx hfix
  obtain ⟨k, hk, hkp⟩ := gp_orb i hi x hx (fun j hj => by
    have := hfix j hj
    simpa [app, show j < 31671 by omega] using this)
  refine ⟨k, hk, fun j hj => ?_, ?_⟩
  · have := tauP_fix hi hk hj (show j < 31671 by omega)
    simpa [fi23Path, app, show j < 31671 by omega] using this
  · have h1 := tauP_base hi hk
    simp only [fi23Path, app, show i < 31671 by omega, dif_pos]
    rw [h1, hkp]

/-- Stabiliser-chain cover for `Gp` along the certified path: elements fixing the first `i` points are covered by the transversal at level `i`. -/
theorem fi23_cover :
    ∀ i < 6, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
      ∃ τ ∈ Gp, ∃ t ∈ pathTs fi23Path i, (pathEnc fi23Path).PR t τ ∧ (∀ j < i, app τ j = j) ∧
        app τ i = app x i := pathTs_cover fi23Path fi23_cover_raw

/-- The only element of `Gp` fixing the first six points is the identity. -/
theorem fi23_base : ∀ x ∈ Gp, (∀ j < 6, app x j = j) → x = 1 := by
  intro x hx h
  exact gp_base x hx (fun j hj => by
    have := h j hj
    simpa [app, show j < 31671 by omega] using this)

end CFSG.LeanEval.Ore.Fi23S
