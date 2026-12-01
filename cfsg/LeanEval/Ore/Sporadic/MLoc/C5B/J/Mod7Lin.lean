module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.PGroup
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# An element of order dividing `7` acts trivially on every proper invariant subspace of `𝔽₅⁶`

`7 ∣ 5⁶ - 1` but `7 ∤ 5ⁱ - 1` for `i < 6`; we prove the consequence we need by counting fixed points of
the cyclic `7`-group `⟨g⟩` on an invariant subspace `W` (`|W| = 5^a`, `a ≤ 5`).
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

section Lin

instance fact_prime_five' : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

variable {V : Type*} [AddCommGroup V] [Module (ZMod 5) V] [Finite V]

theorem fix_of_iterate_seven (g : V →ₗ[ZMod 5] V) (hg : ∀ v, g^[7] v = v)
    (W : Submodule (ZMod 5) V) (hW : ∀ w ∈ W, g w ∈ W)
    (hlt : Module.finrank (ZMod 5) W < 6) : ∀ w ∈ W, g w = w := by
  haveI : Module.Finite (ZMod 5) V := Module.Finite.of_finite
  haveI : Module.Finite (ZMod 5) W := Module.Finite.of_finite
  haveI : Finite W := inferInstance
  have hinj : Function.Injective g := by
    have h1 : Function.Injective (g^[6] ∘ g) := by
      rw [← Function.iterate_succ]
      intro a b h
      have h' : g^[7] a = g^[7] b := h
      rwa [hg, hg] at h'
    exact Function.Injective.of_comp h1
  let gW : W →ₗ[ZMod 5] W := g.restrict hW
  have hgW : ∀ w : W, ((gW w : W) : V) = g w := fun w => rfl
  have hinjW : Function.Injective gW := fun a b h => by
    apply Subtype.ext
    apply hinj
    have := congrArg Subtype.val h
    simpa [hgW] using this
  let up : Equiv.Perm W := Equiv.ofBijective gW ⟨hinjW, Finite.surjective_of_injective hinjW⟩
  have hup : ∀ w, up w = gW w := fun w => rfl
  have hitW : ∀ (n : ℕ) (w : W), ((up^[n] w : W) : V) = g^[n] (w : V) := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hup]
      rfl
  have hup7 : up ^ 7 = 1 := by
    ext w
    show ((up ^ 7) w : V) = w
    rw [Equiv.Perm.coe_pow, hitW, hg]
  have hord : orderOf up ∣ 7 := orderOf_dvd_of_pow_eq_one hup7
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpg : IsPGroup 7 (Subgroup.zpowers up) := by
    rcases (Nat.dvd_prime (by decide)).1 hord with h | h
    · exact IsPGroup.of_card (n := 0) (by rw [Nat.card_zpowers, h]; rfl)
    · exact IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, h]; rfl)
  have hmod := hpg.card_modEq_card_fixedPoints W
  -- the fixed points are the kernel of `gW - 1`
  let F : Submodule (ZMod 5) W := LinearMap.ker (gW - 1)
  have hfix : ∀ w : W, w ∈ MulAction.fixedPoints (Subgroup.zpowers up) W ↔ w ∈ F := by
    intro w
    rw [MulAction.mem_fixedPoints, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    constructor
    · intro h
      have := h ⟨up, Subgroup.mem_zpowers up⟩
      exact (hup w).symm.trans this |>.symm ▸ rfl
    · intro h m
      obtain ⟨m, hm⟩ := m
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hm
      exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (by rw [hup]; simpa using h) n
  have hcardF : Nat.card (MulAction.fixedPoints (Subgroup.zpowers up) W) = Nat.card F :=
    Nat.card_congr (Equiv.subtypeEquivRight hfix)
  rw [hcardF, Module.natCard_eq_pow_finrank (K := ZMod 5) (V := W),
    Module.natCard_eq_pow_finrank (K := ZMod 5) (V := F), Nat.card_zmod] at hmod
  have hle : Module.finrank (ZMod 5) F ≤ Module.finrank (ZMod 5) W := Submodule.finrank_le F
  have heq : Module.finrank (ZMod 5) F = Module.finrank (ZMod 5) W := by
    generalize Module.finrank (ZMod 5) F = k at *
    generalize Module.finrank (ZMod 5) W = a at *
    interval_cases a <;> interval_cases k <;> simp_all [Nat.ModEq] <;> omega
  have hF : F = ⊤ := Submodule.eq_top_of_finrank_eq heq
  intro w hw
  have : (⟨w, hw⟩ : W) ∈ F := by rw [hF]; trivial
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
  exact congrArg Subtype.val this

end Lin

open Matrix in
/-- an order-dividing-`7` matrix commuting with `N` acts trivially on each proper eigenspace of `N` -/
theorem mulVec_eq_of_eigen (X N : Matrix (Fin 6) (Fin 6) (ZMod 5)) (hX : X ^ 7 = 1)
    (hc : X * N = N * X) (s : ZMod 5) (hne : ∃ v, N *ᵥ v ≠ s • v) :
    ∀ v, N *ᵥ v = s • v → X *ᵥ v = v := by
  let W : Submodule (ZMod 5) (Fin 6 → ZMod 5) := LinearMap.ker (Matrix.toLin' (N - s • 1))
  have hmem : ∀ v, v ∈ W ↔ N *ᵥ v = s • v := by
    intro v
    simp only [W, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, sub_eq_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hinv : ∀ w ∈ W, (Matrix.toLin' X) w ∈ W := by
    intro w hw
    rw [hmem] at hw ⊢
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hw,
      Matrix.mulVec_smul]
  have hit : ∀ (n : ℕ) (v : Fin 6 → ZMod 5), (⇑(Matrix.toLin' X))^[n] v = (X ^ n) *ᵥ v := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih => intro v; rw [Function.iterate_succ_apply, ih, Matrix.toLin'_apply,
        Matrix.mulVec_mulVec, ← pow_succ]
  have hlt : Module.finrank (ZMod 5) W < 6 := by
    have hne' : W ≠ ⊤ := by
      intro h
      obtain ⟨v, hv⟩ := hne
      exact hv ((hmem v).1 (by rw [h]; trivial))
    have := Submodule.finrank_lt hne'
    rwa [Module.finrank_fin_fun] at this
  have := fix_of_iterate_seven (Matrix.toLin' X) (fun v => by rw [hit, hX, Matrix.one_mulVec]) W hinv hlt
  intro v hv
  exact this v ((hmem v).2 hv)

open Matrix in
/-- **no element of order `7` of `GL₆(𝔽₅)` commutes with an involution `≠ ±1`** -/
theorem eq_one_of_commute_seven (X N : Matrix (Fin 6) (Fin 6) (ZMod 5)) (hX : X ^ 7 = 1)
    (hc : X * N = N * X) (hN : N * N = 1) (h1 : N ≠ 1) (h2 : N ≠ -1) : X = 1 := by
  have e1 : ∃ v, N *ᵥ v ≠ (1 : ZMod 5) • v := by
    by_contra h
    push Not at h
    apply h1
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    simp [Matrix.toLin'_apply, h v]
  have e2 : ∃ v, N *ᵥ v ≠ (-1 : ZMod 5) • v := by
    by_contra h
    push Not at h
    apply h2
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    simp [Matrix.toLin'_apply, h v]
  have a1 := mulVec_eq_of_eigen X N hX hc 1 e1
  have a2 := mulVec_eq_of_eigen X N hX hc (-1) e2
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  simp only [Matrix.toLin'_apply]
  have hv : v = (3 : ZMod 5) • (v + N *ᵥ v) + (3 : ZMod 5) • (v - N *ᵥ v) := by
    rw [← smul_add]
    have : v + N *ᵥ v + (v - N *ᵥ v) = (2 : ZMod 5) • v := by
      rw [two_smul]; abel
    rw [this, smul_smul]
    have h6 : (3 : ZMod 5) * 2 = 1 := by decide
    rw [h6, one_smul]
  have hp : N *ᵥ (v + N *ᵥ v) = (1 : ZMod 5) • (v + N *ᵥ v) := by
    rw [one_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hN, Matrix.one_mulVec, add_comm]
  have hm : N *ᵥ (v - N *ᵥ v) = (-1 : ZMod 5) • (v - N *ᵥ v) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hN, Matrix.one_mulVec, neg_one_smul, neg_sub]
  have key := congrArg (fun u => X *ᵥ u) hv
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at key
  rw [a1 _ hp, a2 _ hm, ← hv] at key
  rw [Matrix.one_mulVec]
  exact key

end CFSG.LeanEval.Ore.M.C5B
