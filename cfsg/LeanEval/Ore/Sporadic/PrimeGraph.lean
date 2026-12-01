module

public import LeanEval.Ore.Sporadic.Local.CyclicFixCount
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Prime-graph exclusions: the fixed-space argument for commuting `u`, `w` over a finite field

Field-generic core of `Ly77.no_comm_mat`.  `U ^ r = 1`, `M ^ s = 1` commute, `A` commutes with both and
`W = ker A` (row vectors `v A = 0`) has `M` acting without nonzero fixed vector.  For `R = W (U - 1)`:
* `⟨M⟩` and `⟨U⟩` act freely on `R ∖ 0`, so `|K| ^ dim R ≡ 1 (mod s)` and `(mod r)`;
* `dim W - dim ker (U - 1) ≤ dim R ≤ dim W`.
-/

public section

namespace CFSG.LeanEval.Ore.PrimeGraph

open Matrix CFSG.LeanEval.Ore.Cyclic.FixCount

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}

/-- Free-orbit counting: `g ^ q = 1`, `S` is `g`-invariant and `g` fixes no nonzero vector of `S`
⟹ `|K| ^ dim S ≡ 1 (mod q)`. -/
theorem card_modEq_one {g : Matrix (Fin n) (Fin n) K} {q : ℕ} [Fact q.Prime] (hg : g ^ q = 1)
    (S : Submodule K (Fin n → K)) (hS : ∀ v ∈ S, v ᵥ* g ∈ S)
    (hfree : ∀ v ∈ S, v ᵥ* g = v → v = 0) :
    Fintype.card K ^ Module.finrank K S ≡ 1 [MOD q] := by
  classical
  let σ : Function.End S := fun v => ⟨v.1 ᵥ* g, hS v.1 v.2⟩
  have hpow : ∀ m : ℕ, ∀ v : S, ((σ ^ m) v).1 = v.1 ᵥ* g ^ m := by
    intro m
    induction m with
    | zero => intro v; simp; rfl
    | succ m ih =>
      intro v
      rw [pow_succ]
      change ((σ ^ m) (σ v)).1 = _
      rw [ih]
      change (v.1 ᵥ* g) ᵥ* g ^ m = _
      rw [vecMul_vecMul, ← pow_succ']
  have hσ : σ ^ q ^ 1 = 1 := by
    rw [pow_one]
    funext v
    apply Subtype.ext
    rw [hpow, hg, vecMul_one]
    rfl
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := q) (n := 1) hσ
  have e : Function.fixedPoints σ ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0, by
        rw [Function.mem_fixedPoints, Function.IsFixedPt]
        apply Subtype.ext
        change (0 : Fin n → K) ᵥ* g = 0
        rw [zero_vecMul]⟩
      left_inv := fun x => by
        have h := x.2
        rw [Function.mem_fixedPoints, Function.IsFixedPt] at h
        have h' := hfree x.1.1 x.1.2 (congrArg Subtype.val h)
        apply Subtype.ext; apply Subtype.ext
        exact h'.symm
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_unit] at hmod
  have hc : Nat.card S = Fintype.card K ^ Module.finrank K S := by
    rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card]
  rw [← hc, Nat.card_eq_fintype_card]
  convert hmod

/-- `u` has no nonzero fixed vector on `(u - 1) S` when `u ^ r = 1` and `r ≠ 0` in `K`. -/
theorem free_U {U : Matrix (Fin n) (Fin n) K} {r : ℕ} (hU : U ^ r = 1) (hr : (r : K) ≠ 0)
    {y : Fin n → K} (hfix : y ᵥ* (U - 1) ᵥ* U = y ᵥ* (U - 1)) : y ᵥ* (U - 1) = 0 := by
  have hgeom : (U - 1) * (∑ i ∈ Finset.range r, U ^ i) = U ^ r - 1 := mul_geom_sum U r
  have h1 : y ᵥ* (U - 1) ᵥ* (∑ i ∈ Finset.range r, U ^ i) = 0 := by
    rw [vecMul_vecMul, hgeom, hU, sub_self, vecMul_zero]
  have hp := vecMul_pow_of_fix hfix
  have h2 : y ᵥ* (U - 1) ᵥ* (∑ i ∈ Finset.range r, U ^ i) = (r : K) • (y ᵥ* (U - 1)) := by
    rw [vecMul_sum]
    simp only [hp, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul K]
  rw [h1] at h2
  rcases smul_eq_zero.1 h2.symm with h | h
  · exact absurd h hr
  · exact h

/-- `dim (W f) ≥ dim W - dim ker f`. -/
theorem finrank_map_ge (f : (Fin n → K) →ₗ[K] (Fin n → K)) (W : Submodule K (Fin n → K)) :
    Module.finrank K W ≤ Module.finrank K (W.map f) + Module.finrank K (LinearMap.ker f) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  rw [LinearMap.range_domRestrict] at hrn
  have hk : Module.finrank K (LinearMap.ker (f.domRestrict W)) ≤
      Module.finrank K (LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq W (LinearMap.ker (f.domRestrict W))]
    apply Submodule.finrank_mono
    rintro _ ⟨x, hx, rfl⟩
    have hx' : f.domRestrict W x = 0 := hx
    rw [LinearMap.mem_ker]
    exact hx'
  omega

/-- **Core contradiction.**  `U ^ r = 1`, `M ^ s = 1` commute (`r`, `s` prime, `r ≠ 0` in `K`); `A`
commutes with `U` and `M`; `M` fixes no nonzero vector of `W = ker A`; `dim W = d`,
`dim ker (U - 1) ≤ f`; and no `ρ ∈ [d - f, d]` has `|K| ^ ρ ≡ 1` modulo both `r` and `s`. -/
theorem no_comm_mat {U M A : Matrix (Fin n) (Fin n) K} {r s d f : ℕ} [Fact r.Prime] [Fact s.Prime]
    (hU : U ^ r = 1) (hM : M ^ s = 1) (hrK : (r : K) ≠ 0) (hc : U * M = M * U)
    (hAU : A * U = U * A) (hAM : A * M = M * A)
    (hfreeM : ∀ v : Fin n → K, v ᵥ* A = 0 → v ᵥ* M = v → v = 0)
    (hW : Module.finrank K (LinearMap.ker (vecMulLinear A)) = d)
    (hF : Module.finrank K (LinearMap.ker (vecMulLinear (U - 1))) ≤ f)
    (harith : ∀ ρ, d - f ≤ ρ → ρ ≤ d →
      ¬ (Fintype.card K ^ ρ ≡ 1 [MOD r] ∧ Fintype.card K ^ ρ ≡ 1 [MOD s])) : False := by
  classical
  set W := LinearMap.ker (vecMulLinear A) with hWdef
  have memW : ∀ v, v ∈ W ↔ v ᵥ* A = 0 := fun v => by
    rw [hWdef, LinearMap.mem_ker, vecMulLinear_apply]
  set fl : (Fin n → K) →ₗ[K] (Fin n → K) := vecMulLinear (U - 1) with hf
  set R := W.map fl with hR
  have memR : ∀ v, v ∈ R ↔ ∃ y, y ᵥ* A = 0 ∧ y ᵥ* (U - 1) = v := by
    intro v
    rw [hR, Submodule.mem_map]
    simp only [memW, hf, vecMulLinear_apply]
  have hUA : (U - 1) * A = A * (U - 1) := by rw [sub_mul, mul_sub, hAU, one_mul, mul_one]
  have hRW : ∀ v ∈ R, v ᵥ* A = 0 := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := (memR v).1 hv
    rw [vecMul_vecMul, hUA, ← vecMul_vecMul, hy, zero_vecMul]
  have hUM : (U - 1) * M = M * (U - 1) := by rw [sub_mul, mul_sub, hc, one_mul, mul_one]
  have hRM : ∀ v ∈ R, v ᵥ* M ∈ R := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := (memR v).1 hv
    refine (memR _).2 ⟨y ᵥ* M, ?_, ?_⟩
    · rw [vecMul_vecMul, ← hAM, ← vecMul_vecMul, hy, zero_vecMul]
    · rw [vecMul_vecMul, vecMul_vecMul, hUM]
  have hUU : (U - 1) * U = U * (U - 1) := by rw [sub_mul, mul_sub, one_mul, mul_one]
  have hRU : ∀ v ∈ R, v ᵥ* U ∈ R := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := (memR v).1 hv
    refine (memR _).2 ⟨y ᵥ* U, ?_, ?_⟩
    · rw [vecMul_vecMul, ← hAU, ← vecMul_vecMul, hy, zero_vecMul]
    · rw [vecMul_vecMul, vecMul_vecMul, hUU]
  have hfreeM' : ∀ v ∈ R, v ᵥ* M = v → v = 0 := fun v hv hfix => hfreeM v (hRW v hv) hfix
  have hfreeU : ∀ v ∈ R, v ᵥ* U = v → v = 0 := by
    intro v hv hfix
    obtain ⟨y, -, rfl⟩ := (memR _).1 hv
    exact free_U hU hrK hfix
  have cs := card_modEq_one hM R hRM hfreeM'
  have cr := card_modEq_one hU R hRU hfreeU
  have hge := finrank_map_ge fl W
  have hle := Submodule.finrank_map_le fl W
  rw [← hR] at hge hle
  exact harith _ (by omega) (by omega) ⟨cr, cs⟩

end CFSG.LeanEval.Ore.PrimeGraph
