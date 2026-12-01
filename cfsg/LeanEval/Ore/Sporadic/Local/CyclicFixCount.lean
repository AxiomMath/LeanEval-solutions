module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import LeanEval.Ore.Sporadic.Local.Sylow

/-!
# Fixed-space counting for commuting elements (any finite field)

For a representation `ρ : G →* Matrix (Fin n) (Fin n) K`, `K` a finite field, and commuting `u`, `w`
with `w ^ q = 1` (`q` prime): `⟨w⟩` acts on `W = Fix(u)`, its fixed points are `W ∩ Fix(w)`, so
`|K| ^ dim W ≡ |K| ^ f (mod q)` with `f = dim (W ∩ Fix w) ≤ dim Fix(w), dim W`.
-/

public section

namespace CFSG.LeanEval.Ore.Cyclic.FixCount

open Matrix

variable {G : Type*} [Group G] {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}

/-- Row-vector fixed space of `ρ g`. -/
@[expose] def fixS (ρ : G →* Matrix (Fin n) (Fin n) K) (g : G) : Submodule K (Fin n → K) :=
  LinearMap.eqLocus (vecMulLinear (ρ g)) LinearMap.id

theorem mem_fixS {ρ : G →* Matrix (Fin n) (Fin n) K} {g : G} {v : Fin n → K} :
    v ∈ fixS ρ g ↔ v ᵥ* ρ g = v := by
  rw [fixS, LinearMap.mem_eqLocus, vecMulLinear_apply, LinearMap.id_apply]

theorem count_modEq (ρ : G →* Matrix (Fin n) (Fin n) K) {u w : G} (hc : Commute u w) {q : ℕ}
    [Fact q.Prime] (hw : w ^ q = 1) :
    ∃ f, f ≤ Module.finrank K (fixS ρ w) ∧ f ≤ Module.finrank K (fixS ρ u) ∧
      Fintype.card K ^ Module.finrank K (fixS ρ u) ≡ Fintype.card K ^ f [MOD q] := by
  classical
  set W := fixS ρ u
  set F := fixS ρ w
  have hcm : ρ w * ρ u = ρ u * ρ w := by rw [← map_mul, ← map_mul, hc.eq.symm]
  have hmem : ∀ v ∈ W, v ᵥ* ρ w ∈ W := by
    intro v hv
    rw [mem_fixS] at hv ⊢
    rw [vecMul_vecMul, hcm, ← vecMul_vecMul, hv]
  let σ : Function.End W := fun v => ⟨v.1 ᵥ* ρ w, hmem v.1 v.2⟩
  have hpow : ∀ m : ℕ, ∀ v : W, ((σ ^ m) v).1 = v.1 ᵥ* ρ (w ^ m) := by
    intro m
    induction m with
    | zero => intro v; simp [map_one]; rfl
    | succ m ih =>
      intro v
      rw [pow_succ]
      change ((σ ^ m) (σ v)).1 = _
      rw [ih]
      change (v.1 ᵥ* ρ w) ᵥ* ρ (w ^ m) = _
      rw [vecMul_vecMul, ← map_mul, ← pow_succ']
  have hσ : σ ^ q ^ 1 = 1 := by
    rw [pow_one]
    funext v
    apply Subtype.ext
    rw [hpow, hw, map_one, vecMul_one]
    rfl
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := q) (n := 1) hσ
  have e : Function.fixedPoints σ ≃ (W ⊓ F : Submodule K (Fin n → K)) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, by
        have h := x.2
        rw [Function.mem_fixedPoints, Function.IsFixedPt] at h
        have := congrArg Subtype.val h
        exact mem_fixS.2 this⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, by
        rw [Function.mem_fixedPoints, Function.IsFixedPt]
        apply Subtype.ext
        exact mem_fixS.1 y.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  refine ⟨Module.finrank K (W ⊓ F : Submodule K (Fin n → K)),
    Submodule.finrank_mono inf_le_right, Submodule.finrank_mono inf_le_left, ?_⟩
  rw [← Module.card_eq_pow_finrank (K := K) (V := W), ← Module.card_eq_pow_finrank (K := K),
    ← Fintype.card_congr e]
  exact hmod

/-- The exclusion form: if no `f ≤ min(dim Fix w, dim Fix u)` satisfies the congruence, `u` and
`w` do not commute. -/
theorem not_commute_of_count (ρ : G →* Matrix (Fin n) (Fin n) K) {u w : G} {q : ℕ}
    [Fact q.Prime] (hw : w ^ q = 1)
    (h : ∀ f, f ≤ Module.finrank K (fixS ρ w) → f ≤ Module.finrank K (fixS ρ u) →
      ¬ Fintype.card K ^ Module.finrank K (fixS ρ u) ≡ Fintype.card K ^ f [MOD q]) :
    ¬ Commute u w := fun hc => by
  obtain ⟨f, h1, h2, h3⟩ := count_modEq ρ hc hw
  exact h f h1 h2 h3

/-! ### Invariance under powers and conjugation; transfer along Sylow -/

theorem vecMul_pow_of_fix {M : Matrix (Fin n) (Fin n) K} {v : Fin n → K} (h : v ᵥ* M = v) :
    ∀ m : ℕ, v ᵥ* M ^ m = v
  | 0 => by rw [pow_zero, vecMul_one]
  | m + 1 => by rw [pow_succ, ← vecMul_vecMul, vecMul_pow_of_fix h m, h]

theorem fixS_le_pow (ρ : G →* Matrix (Fin n) (Fin n) K) (g : G) (m : ℕ) :
    fixS ρ g ≤ fixS ρ (g ^ m) := by
  intro v hv
  rw [mem_fixS] at hv ⊢
  rw [map_pow]
  exact vecMul_pow_of_fix hv m

theorem fixS_pow_eq (ρ : G →* Matrix (Fin n) (Fin n) K) {g : G} {m : ℕ}
    (hm : Nat.Coprime m (orderOf g)) : fixS ρ (g ^ m) = fixS ρ g := by
  refine le_antisymm ?_ (fixS_le_pow ρ g m)
  obtain ⟨m', hm'⟩ := exists_pow_eq_self_of_coprime hm
  have := fixS_le_pow ρ (g ^ m) m'
  rwa [hm'] at this

theorem finrank_fixS_conj (ρ : G →* Matrix (Fin n) (Fin n) K) (x g : G) :
    Module.finrank K (fixS ρ (x * g * x⁻¹)) = Module.finrank K (fixS ρ g) := by
  have hx : ρ x⁻¹ * ρ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hx' : ρ x * ρ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofLinear (vecMulLinear (ρ x⁻¹)) (vecMulLinear (ρ x))
      (LinearMap.ext fun v => by simp [vecMul_vecMul, hx'])
      (LinearMap.ext fun v => by simp [vecMul_vecMul, hx])
  have hmap : (fixS ρ g).map (e : (Fin n → K) →ₗ[K] (Fin n → K)) = fixS ρ (x * g * x⁻¹) := by
    ext v
    rw [Submodule.mem_map, mem_fixS, map_mul, map_mul]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_fixS] at hw
      change w ᵥ* ρ x⁻¹ ᵥ* (ρ x * ρ g * ρ x⁻¹) = w ᵥ* ρ x⁻¹
      rw [vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hx, Matrix.one_mul,
        ← vecMul_vecMul, hw]
    · intro hv
      refine ⟨v ᵥ* ρ x, ?_, ?_⟩
      · rw [mem_fixS]
        calc v ᵥ* ρ x ᵥ* ρ g = v ᵥ* (ρ x * ρ g * ρ x⁻¹) ᵥ* ρ x := by
              rw [vecMul_vecMul, vecMul_vecMul, Matrix.mul_assoc, Matrix.mul_assoc, hx,
                Matrix.mul_one]
          _ = v ᵥ* ρ x := by rw [hv]
      · change v ᵥ* ρ x ᵥ* ρ x⁻¹ = v
        rw [vecMul_vecMul, hx', vecMul_one]
  rw [← hmap, LinearEquiv.finrank_map_eq]

theorem finrank_fixS_of_order [Finite G] (ρ : G →* Matrix (Fin n) (Fin n) K) {p : ℕ}
    (hp : p.Prime) (hnd : ¬ p ^ 2 ∣ Nat.card G) {z u : G} (hz : orderOf z = p)
    (hu : orderOf u = p) :
    Module.finrank K (fixS ρ u) = Module.finrank K (fixS ρ z) := by
  have hdvd : p ∣ Nat.card G := hz ▸ orderOf_dvd_natCard z
  obtain ⟨x, k, hk0, hkp, hx⟩ := CFSG.LeanEval.Ore.exists_conj_eq_pow hp hdvd hnd hz hu
  rw [← finrank_fixS_conj ρ x u, hx, fixS_pow_eq]
  rw [hz]
  exact ((Nat.Prime.coprime_iff_not_dvd hp).2 (fun hd => by
    have := Nat.le_of_dvd hk0 hd; omega)).symm

end CFSG.LeanEval.Ore.Cyclic.FixCount
