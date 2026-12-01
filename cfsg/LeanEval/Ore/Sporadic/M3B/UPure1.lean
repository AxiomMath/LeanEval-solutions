module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.FieldTheory.Finite.Basic

/-!
# u-pure 2-groups, part 1: eigenspaces of involutions over `𝔽₃`

Linear algebra for the order-32 lemma (`tasks/spor-M-3B-research.md` §2.5, steps 1–2).
`V` is a finite-dimensional `𝔽₃`-space with an alternating nondegenerate form `B`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B.UPure

open Module

abbrev K := ZMod 3

instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Fixed space of `x`. -/
def fixS (x : V →ₗ[K] V) : Submodule K V := LinearMap.ker (x - 1)
/-- `(-1)`-eigenspace of `x`. -/
def negS (x : V →ₗ[K] V) : Submodule K V := LinearMap.ker (x + 1)

theorem mem_fixS {x : V →ₗ[K] V} {v : V} : v ∈ fixS x ↔ x v = v := by
  simp [fixS, sub_eq_zero]

theorem mem_negS {x : V →ₗ[K] V} {v : V} : v ∈ negS x ↔ x v = -v := by
  simp [negS, add_eq_zero_iff_eq_neg]

theorem two_ne_zero' : (2 : K) ≠ 0 := by decide

theorem eq_zero_of_two_smul {v : V} (h : (2 : K) • v = 0) : v = 0 := by
  have h4 : (2 : K) * 2 = 1 := by decide
  have : ((2 : K) * 2) • v = 0 := by rw [mul_smul, h, smul_zero]
  rwa [h4, one_smul] at this

theorem eq_zero_of_add_self {v : V} (h : v + v = 0) : v = 0 :=
  eq_zero_of_two_smul (by rw [two_smul]; exact h)

/-- The decomposition `v = 2(v + xv) + 2(v - xv)` (valid in characteristic 3). -/
theorem decomp_vec (x : V →ₗ[K] V) (v : V) :
    v = (2 : K) • (v + x v) + (2 : K) • (v - x v) := by
  rw [← smul_add]
  have : v + x v + (v - x v) = (2 : K) • v := by rw [two_smul]; abel
  rw [this, smul_smul]
  have h4 : (2 : K) * 2 = 1 := by decide
  rw [h4, one_smul]

variable {x y : V →ₗ[K] V}

theorem add_mem_fixS (hx : x * x = 1) (v : V) : v + x v ∈ fixS x := by
  rw [mem_fixS, map_add]
  have : x (x v) = v := by simpa using congrArg (· v) hx
  rw [this, add_comm]

theorem sub_mem_negS (hx : x * x = 1) (v : V) : v - x v ∈ negS x := by
  rw [mem_negS, map_sub]
  have : x (x v) = v := by simpa using congrArg (· v) hx
  rw [this, neg_sub]

theorem fixS_inf_negS : fixS x ⊓ negS x = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_inf, mem_fixS, mem_negS] at hv
  have : v + v = 0 := by
    have := hv.1.symm.trans hv.2
    rw [eq_neg_iff_add_eq_zero] at this
    exact this
  exact (Submodule.mem_bot K).2 (eq_zero_of_add_self this)

/-- An `x`-stable subspace `W` on which `x` is an involution splits as
`(W ⊓ fix x) ⊕ (W ⊓ neg x)`. -/
theorem finrank_split' [FiniteDimensional K V] (W : Submodule K V)
    (hW : ∀ v ∈ W, x v ∈ W) (hxW : ∀ v ∈ W, x (x v) = v) :
    finrank K (W ⊓ fixS x : Submodule K V) + finrank K (W ⊓ negS x : Submodule K V) =
      finrank K W := by
  have hsup : (W ⊓ fixS x) ⊔ (W ⊓ negS x) = W := by
    apply le_antisymm (sup_le inf_le_left inf_le_left)
    intro v hv
    rw [decomp_vec x v]
    refine Submodule.add_mem_sup ?_ ?_
    · refine ⟨W.smul_mem _ (W.add_mem hv (hW v hv)), (fixS x).smul_mem _ ?_⟩
      rw [mem_fixS, map_add, hxW v hv, add_comm]
    · refine ⟨W.smul_mem _ (W.sub_mem hv (hW v hv)), (negS x).smul_mem _ ?_⟩
      rw [mem_negS, map_sub, hxW v hv, neg_sub]
  have hinf : (W ⊓ fixS x) ⊓ (W ⊓ negS x) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have : v ∈ fixS x ⊓ negS x := ⟨hv.1.2, hv.2.2⟩
    rw [fixS_inf_negS] at this
    exact this
  have := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ fixS x) (W ⊓ negS x)
  rw [hsup, hinf, finrank_bot, add_zero] at this
  exact this.symm

theorem finrank_split [FiniteDimensional K V] (hx : x * x = 1) (W : Submodule K V)
    (hW : ∀ v ∈ W, x v ∈ W) :
    finrank K (W ⊓ fixS x : Submodule K V) + finrank K (W ⊓ negS x : Submodule K V) =
      finrank K W :=
  finrank_split' W hW (fun v _ => by simpa using congrArg (· v) hx)

theorem finrank_fix_add_neg [FiniteDimensional K V] (hx : x * x = 1) :
    finrank K (fixS x) + finrank K (negS x) = finrank K V := by
  have := finrank_split hx ⊤ (fun _ _ => Submodule.mem_top)
  rwa [top_inf_eq, top_inf_eq, finrank_top] at this

/-- Subspaces stable under a commuting map. -/
theorem fixS_stable (hxy : x * y = y * x) {v : V} (hv : v ∈ fixS x) : y v ∈ fixS x := by
  rw [mem_fixS] at hv ⊢
  have := congrArg (· v) hxy
  simp only [Module.End.mul_apply] at this
  rw [this, hv]

theorem negS_stable (hxy : x * y = y * x) {v : V} (hv : v ∈ negS x) : y v ∈ negS x := by
  rw [mem_negS] at hv ⊢
  have := congrArg (· v) hxy
  simp only [Module.End.mul_apply] at this
  rw [this, hv, map_neg]

/-- The four joint eigenspaces of two commuting involutions. -/
def pc (x y : V →ₗ[K] V) (sx sy : Bool) : Submodule K V :=
  (if sx then fixS x else negS x) ⊓ (if sy then fixS y else negS y)

theorem fixS_mul_inf_fixS (hxy : x * y = y * x) (hx : x * x = 1) :
    fixS (x * y) ⊓ fixS x = fixS x ⊓ fixS y := by
  ext v
  simp only [Submodule.mem_inf, mem_fixS, Module.End.mul_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    have : x (y v) = x v := by rw [h1, h2]
    have hxx : ∀ w, x (x w) = w := fun w => by simpa using congrArg (· w) hx
    have := congrArg x this
    rwa [hxx, hxx] at this
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h2, h1], h1⟩

theorem fixS_mul_inf_negS (hxy : x * y = y * x) (hx : x * x = 1) :
    fixS (x * y) ⊓ negS x = negS x ⊓ negS y := by
  ext v
  simp only [Submodule.mem_inf, mem_fixS, mem_negS, Module.End.mul_apply]
  have hxx : ∀ w, x (x w) = w := fun w => by simpa using congrArg (· w) hx
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    have h3 : x (x (y v)) = x v := by rw [h1]
    rw [hxx, h2] at h3
    exact h3
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h2, map_neg, h1, neg_neg], h1⟩

/-- **Klein pieces.** For commuting involutions `x, y` with `fix x`, `fix y`, `fix xy` of
dimension 8 in a 12-dimensional space, the four joint eigenspaces have dimensions 6, 2, 2, 2. -/
theorem klein_dims [FiniteDimensional K V] (hV : finrank K V = 12)
    (hx : x * x = 1) (hy : y * y = 1) (hxy : x * y = y * x)
    (fx : finrank K (fixS x) = 8) (fy : finrank K (fixS y) = 8)
    (fxy : finrank K (fixS (x * y)) = 8) :
    finrank K (fixS x ⊓ fixS y : Submodule K V) = 6 ∧
      finrank K (fixS x ⊓ negS y : Submodule K V) = 2 ∧
      finrank K (negS x ⊓ fixS y : Submodule K V) = 2 ∧
      finrank K (negS x ⊓ negS y : Submodule K V) = 2 := by
  have hyx : y * x = x * y := hxy.symm
  have hxyinv : (x * y) * (x * y) = 1 := by
    calc (x * y) * (x * y) = x * (y * x) * y := by simp [mul_assoc]
      _ = x * (x * y) * y := by rw [hyx]
      _ = 1 := by rw [← mul_assoc, hx, one_mul, hy]
  -- split fix x and neg x by y
  have s1 := finrank_split hy (fixS x) (fun v hv => fixS_stable hxy hv)
  have s2 := finrank_split hy (negS x) (fun v hv => negS_stable hxy hv)
  -- split fix y by x
  have s3 := finrank_split hx (fixS y) (fun v hv => fixS_stable hyx hv)
  -- split fix (xy) by x
  have hst : ∀ v ∈ fixS (x * y), x v ∈ fixS (x * y) := fun v hv =>
    fixS_stable (by rw [mul_assoc, ← hxy, ← mul_assoc, hx]) hv
  have s4 := finrank_split hx (fixS (x * y)) hst
  rw [fixS_mul_inf_fixS hxy hx, fixS_mul_inf_negS hxy hx] at s4
  have t := finrank_fix_add_neg hx
  rw [inf_comm (fixS y) (fixS x), inf_comm (fixS y) (negS x)] at s3
  omega

/-! ## Orthogonality -/

variable (B : LinearMap.BilinForm K V)

/-- `x` preserves `B`. -/
def Pres (x : V →ₗ[K] V) : Prop := ∀ u v, B (x u) (x v) = B u v

theorem ortho_fix_neg {B : LinearMap.BilinForm K V} (hp : Pres B x) {u v : V}
    (hu : u ∈ fixS x) (hv : v ∈ negS x) : B u v = 0 := by
  rw [mem_fixS] at hu
  rw [mem_negS] at hv
  have h := hp u v
  rw [hu, hv, map_neg] at h
  have : B u v + B u v = 0 := by nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact eq_zero_of_add_self this

end CFSG.LeanEval.Ore.M3B.UPure
