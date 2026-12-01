module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Polynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FieldSimp.Lemmas

set_option maxSynthPendingDepth 3

/-!
# Abstract residue model

Let `R` be a local `k`-algebra, domain, with `R ⊆ K` (`K` a `k`-algebra, `IsScalarTower k R K`) and
`v : K → ℤ` a valuation-like function (the order of vanishing at a codimension-one point) with
`R = {v ≥ 0}` and `𝔪 = {v > 0}`.  For a subspace `M ⊆ K` of elements with `v s + e ≥ 0`, there is a
`k`-linear residue map `ev : M → κ(R)` such that `s` is a unit section with transcendental ratio
iff `ev` is nonzero and `ev t / ev s` is transcendental.
-/

@[expose] public noncomputable section

namespace KLOS.NicePencil.GenPos

open Polynomial

theorem transcendental_iff_forall {k κ : Type*} [Field k] [Field κ] [Algebra k κ] (x : κ) :
    Transcendental k x ↔ ∀ P : k[X], P ≠ 0 → aeval x P ≠ 0 := by
  simp only [Transcendental, IsAlgebraic, not_exists, not_and]

theorem residue_model {k R K : Type*} [Field k] [CommRing R] [IsLocalRing R] [IsDomain R]
    [Field K] [Algebra k R] [Algebra R K] [Algebra k K] [IsScalarTower k R K]
    (hinj : Function.Injective (algebraMap R K)) (v : K → ℤ)
    (hv_mul : ∀ a b : K, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b)
    (hmax : ∀ a : R, a ≠ 0 → (a ∈ IsLocalRing.maximalIdeal R ↔ 0 < v (algebraMap R K a)))
    (hrange : ∀ z : K, z ≠ 0 → (z ∈ (algebraMap R K).range ↔ 0 ≤ v z))
    (π : K) (hπ0 : π ≠ 0) (hπ : v π = 1) (hπz : ∀ e : ℤ, v (π ^ e) = e)
    (e : ℤ) (M : Submodule k K) (hM : ∀ s ∈ M, s = 0 ∨ 0 ≤ v s + e) :
    ∃ ev : M →ₗ[k] IsLocalRing.ResidueField R, ∀ s t : M,
      ((s : K) ≠ 0 ∧ v s + e = 0 ∧ ∀ P : k[X], P ≠ 0 →
          aeval ((t : K) / s) P ≠ 0 ∧ v (aeval ((t : K) / s) P) = 0) ↔
        (ev s ≠ 0 ∧ Transcendental k (ev t / ev s)) := by
  classical
  have hπe : ∀ z : ℤ, π ^ z ≠ 0 := fun z => zpow_ne_zero z hπ0
  let ι : R →ₗ[k] K := (IsScalarTower.toAlgHom k R K).toLinearMap
  have hι : Function.Injective ι := fun a b h => hinj h
  have hmem : ∀ s : M, π ^ e * (s : K) ∈ LinearMap.range ι := by
    intro s
    by_cases hs : (s : K) = 0
    · rw [hs, mul_zero]; exact zero_mem _
    have hz : π ^ e * (s : K) ≠ 0 := mul_ne_zero (hπe e) hs
    have h1 : 0 ≤ v (π ^ e * (s : K)) := by
      rw [hv_mul _ _ (hπe e) hs, hπz]
      rcases hM s s.2 with h | h
      · exact absurd h hs
      · omega
    obtain ⟨a, ha⟩ := (hrange _ hz).2 h1
    exact ⟨a, ha⟩
  let φ : M →ₗ[k] LinearMap.range ι :=
    ((LinearMap.mulLeft k (π ^ e)) ∘ₗ M.subtype).codRestrict (LinearMap.range ι) hmem
  let ψ : M →ₗ[k] R := (LinearEquiv.ofInjective ι hι).symm.toLinearMap ∘ₗ φ
  have hψ : ∀ s : M, algebraMap R K (ψ s) = π ^ e * (s : K) := by
    intro s
    have := (LinearEquiv.ofInjective ι hι).apply_symm_apply (φ s)
    have h2 := congrArg Subtype.val this
    exact h2
  let ev : M →ₗ[k] IsLocalRing.ResidueField R :=
    (IsScalarTower.toAlgHom k R (IsLocalRing.ResidueField R)).toLinearMap ∘ₗ ψ
  have hres : ∀ s : M, ev s = algebraMap R (IsLocalRing.ResidueField R) (ψ s) := fun s => rfl
  have hker : ∀ w : R, algebraMap R (IsLocalRing.ResidueField R) w = 0 ↔
      w ∈ IsLocalRing.maximalIdeal R := fun w => IsLocalRing.residue_eq_zero_iff w
  -- (iv)
  have hiv : ∀ w : R, (w ≠ 0 ∧ v (algebraMap R K w) = 0) ↔
      algebraMap R (IsLocalRing.ResidueField R) w ≠ 0 := by
    intro w
    simp only [ne_eq, hker]
    by_cases hw : w = 0
    · simp [hw]
    have hw' : algebraMap R K w ≠ 0 := fun h => hw (hinj (by simpa using h))
    have hnn : 0 ≤ v (algebraMap R K w) := (hrange _ hw').1 ⟨w, rfl⟩
    rw [hmax w hw]
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h; exact ⟨hw, by omega⟩
  have hF2 : ∀ s : M, ev s ≠ 0 ↔ ((s : K) ≠ 0 ∧ v s + e = 0) := by
    intro s
    simp only [hres s, ne_eq, hker]
    by_cases hs : (s : K) = 0
    · have : ψ s = 0 := hinj (by rw [hψ, hs]; simp)
      simp [this, hs]
    have hψ0 : ψ s ≠ 0 := fun h => by
      have := hψ s
      rw [h, map_zero] at this
      exact mul_ne_zero (hπe e) hs this.symm
    rw [hmax _ hψ0, hψ, hv_mul _ _ (hπe e) hs, hπz]
    rcases hM s s.2 with h | h
    · exact absurd h hs
    · constructor
      · intro hn; exact ⟨hs, by omega⟩
      · rintro ⟨-, h2⟩ h3; omega
  have key : ∀ s t : M, (s : K) ≠ 0 → v s + e = 0 →
      ((∀ P : k[X], P ≠ 0 → aeval ((t : K) / s) P ≠ 0 ∧ v (aeval ((t : K) / s) P) = 0) ↔
        Transcendental k (ev t / ev s)) := by
    intro s t hs hv
    have hevs := (hF2 s).2 ⟨hs, hv⟩
    have hunit : IsUnit (ψ s) := by
      by_contra hn
      apply hevs
      rw [hres s, hker]
      exact (IsLocalRing.mem_maximalIdeal _).2 hn
    set a := ψ s with ha
    obtain ⟨ua, hua⟩ := hunit
    let u : R := ψ t * ↑ua⁻¹
    have hπs : π ^ e * (s : K) ≠ 0 := mul_ne_zero (hπe e) hs
    have h1 : algebraMap R K u = (t : K) / s := by
      have hinv : algebraMap R K ↑ua⁻¹ = (algebraMap R K a)⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [← map_mul, ← hua]; simp
      simp only [u, map_mul, hinv, hψ]
      rw [ha, hψ s]
      field_simp [hπe e]
    have h2 : algebraMap R (IsLocalRing.ResidueField R) u = ev t / ev s := by
      have hinv : algebraMap R (IsLocalRing.ResidueField R) ↑ua⁻¹ =
          (algebraMap R (IsLocalRing.ResidueField R) a)⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [← map_mul, ← hua]; simp
      simp only [u, map_mul, hinv, hres]
      rw [div_eq_mul_inv]
    rw [transcendental_iff_forall, ← h2, ← h1]
    refine forall_congr' fun P => imp_congr_right fun _ => ?_
    have e1 : aeval (algebraMap R K u) P = algebraMap R K (aeval u P) :=
      aeval_algebraMap_apply K u P
    have e2 : aeval (algebraMap R (IsLocalRing.ResidueField R) u) P =
        algebraMap R (IsLocalRing.ResidueField R) (aeval u P) :=
      aeval_algebraMap_apply (IsLocalRing.ResidueField R) u P
    rw [e1, e2, ← hiv]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨fun h0 => h (by rw [h0, map_zero]), h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨fun h0 => h (hinj (by rw [h0, map_zero])), h'⟩
  refine ⟨ev, fun s t => ?_⟩
  constructor
  · rintro ⟨hs, hv, hP⟩
    exact ⟨(hF2 s).2 ⟨hs, hv⟩, (key s t hs hv).1 hP⟩
  · rintro ⟨hevs, htr⟩
    obtain ⟨hs, hv⟩ := (hF2 s).1 hevs
    exact ⟨hs, hv, (key s t hs hv).2 htr⟩

end KLOS.NicePencil.GenPos

end
