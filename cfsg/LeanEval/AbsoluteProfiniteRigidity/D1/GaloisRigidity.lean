module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Defs
public import LeanEval.AbsoluteProfiniteRigidity.D1.GaloisRigidity.Generation
public import LeanEval.AbsoluteProfiniteRigidity.D1.GaloisRigidity.Dichotomy
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.IndexNormal

/-!
# D1 node GR: Galois rigidity of `Γ = PSL(2, ℤ[ω])` (BMRS Theorem 6.1)

Up to conjugacy the only not virtually solvable (= Zariski-dense) representations
`Γ → PSL(2, k)`, `k` algebraically closed of characteristic `0`, are the Galois conjugates
`PSL2.map σ` of the inclusion. Intended route: explicit generators `x, y, z` of `Γ` with
`x³ = y² = z² = (yx⁻¹)³ = (zx⁻¹)³ = (yz)³ = 1` (Fine), Fricke trace coordinates, finite case
analysis (the non-inclusion solutions give finite/reducible, hence virtually solvable, images).

Blueprint node D1.a (Theorem 6.1). Paper: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and
hyperbolic geometry*, Ann. of Math. 192 (2020).

Main result: `galois_rigid`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

/-- Galois rigidity (BMRS Theorem 6.1): a not virtually solvable representation `Γ → PSL₂ k` is
  conjugate to `PSL2.map σ` for some embedding `σ : 𝓞 → k`. -/
theorem galois_rigid (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (f : Γ →* PSL2 k)
    (hf : NVS f) : ∃ (σ : 𝓞 →+* k) (g : PSL2 k), ∀ γ, f γ = g * PSL2.map σ γ * g⁻¹ :=
  galois_rigid' f hf

/-- If a subgroup of index `2` contains `g ^ 3` then it contains `g`. -/
theorem mem_of_pow_three_mem_of_index_two {G : Type} [Group G] {H : Subgroup G} (hH : H.index = 2)
    {g : G} (hg : g ^ 3 ∈ H) : g ∈ H := by
  haveI : H.Normal := Subgroup.normal_of_index_eq_two hH
  haveI : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by
    have : Nat.card (G ⧸ H) = 2 := hH
    omega)
  have hc : Nat.card (G ⧸ H) = 2 := hH
  have h2 : ((g : G ⧸ H)) ^ 2 = 1 := by
    have := pow_card_eq_one' (G := G ⧸ H) (x := (g : G ⧸ H))
    rwa [hc] at this
  have h3 : ((g : G ⧸ H)) ^ 3 = 1 := by
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hg
  have : (g : G ⧸ H) = 1 := by
    calc (g : G ⧸ H) = (g : G ⧸ H) ^ 3 * ((g : G ⧸ H) ^ 2)⁻¹ := by group
      _ = 1 := by rw [h2, h3]; simp
  exact (QuotientGroup.eq_one_iff _).mp this

/-- `Γ` has no subgroup of index `2` (all generators have odd order modulo the relations). -/
theorem Γ_no_index_two (H : Subgroup Γ) : H.index ≠ 2 := by
  intro hH
  have hx : Gx ∈ H := mem_of_pow_three_mem_of_index_two hH (by rw [Gx_pow]; exact H.one_mem)
  have hyx : Gy * Gx⁻¹ ∈ H :=
    mem_of_pow_three_mem_of_index_two hH (by rw [Gyx_pow]; exact H.one_mem)
  have hzx : Gz * Gx⁻¹ ∈ H :=
    mem_of_pow_three_mem_of_index_two hH (by rw [Gzx_pow]; exact H.one_mem)
  have hy : Gy ∈ H := by simpa using H.mul_mem hyx hx
  have hz : Gz ∈ H := by simpa using H.mul_mem hzx hx
  have hle : Subgroup.closure ({Gx, Gy, Gz} : Set Γ) ≤ H := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl <;> assumption
  rw [closure_Gxyz] at hle
  have : H = ⊤ := top_le_iff.mp hle
  rw [this, Subgroup.index_top] at hH
  omega

/-- An element whose trace invariant detects `ω`: e.g. `!![1, 1; ω - 1, ω]`, trace `1 + ω = -ω²`,
so `tr (M²) = tr(M)² - 2 = ω - 2`. -/
theorem exists_sqTr_omega : ∃ (γ : Γ) (ω : 𝓞), ω ^ 2 + ω + 1 = 0 ∧
    (∀ x : 𝓞, ∃ a b : ℤ, x = a + b * ω) ∧ PSL2.sqTr [γ] = ω - 2 := by
  have h := omega_spec
  let M : SL2 𝓞 := ⟨!![1, 1; omega - 1, omega], by
    simp [Matrix.det_fin_two]⟩
  refine ⟨PSL2.proj M, omega, h, omega_basis, ?_⟩
  simp only [PSL2.sqTr, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    PSL2.sq_proj, Matrix.trace_fin_two]
  rw [Matrix.SpecialLinearGroup.coe_pow]
  simp [M, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination h

end AbsoluteProfiniteRigidity.Submission.D1
