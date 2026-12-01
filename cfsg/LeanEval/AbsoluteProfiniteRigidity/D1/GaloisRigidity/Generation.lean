module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Defs
public import LeanEval.AbsoluteProfiniteRigidity.FG
public import LeanEval.AbsoluteProfiniteRigidity.Eisenstein

/-!
# D1 node GR: explicit generators `x, y, z` of `Γ = PSL(2, ℤ[ω])` and their relations

Blueprint node D1.a (Theorem 6.1), explicit generators. Paper: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and
hyperbolic geometry*, Ann. of Math. 192 (2020).

Main results: relations `Gx_pow`, `Gy_pow`, `Gz_pow`, `Gyx_pow`, `Gzx_pow`, `Gyz_pow` and generation `closure_Gxyz`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Matrix

section Gen

variable {R : Type} [CommRing R] {ω : R}

/-- The primitive cube root of unity satisfies `ω² = -1 - ω`. -/
theorem w2 (h : ω ^ 2 + ω + 1 = 0) : ω ^ 2 = -1 - ω := by linear_combination h
/-- The primitive cube root of unity satisfies `ω³ = 1`. -/
theorem w3 (h : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by linear_combination (ω - 1) * h

set_option hygiene false in
macro "wring " h:term : tactic =>
  `(tactic| (
    have hw2 := w2 $h
    have hw3 := w3 $h
    have hw4 : ω ^ 4 = ω := by linear_combination ω * hw3
    have hw5 : ω ^ 5 = ω ^ 2 := by linear_combination ω ^ 2 * hw3
    have hw6 : ω ^ 6 = 1 := by linear_combination (ω ^ 3 + 1) * hw3
    have hw7 : ω ^ 7 = ω := by linear_combination (ω ^ 4 + ω) * hw3
    have hw8 : ω ^ 8 = ω ^ 2 := by linear_combination (ω ^ 5 + ω ^ 2) * hw3
    try ring_nf
    try simp only [hw8, hw7, hw6, hw5, hw4, hw3, hw2]
    try ring_nf))


variable (ω) in
/-- `x = [[0, ω], [1+ω, 1]]`. -/
def gx (h : ω ^ 2 + ω + 1 = 0) : SL2 R :=
  ⟨!![0, ω; 1 + ω, 1], by simp [det_fin_two]; linear_combination (-1 : R) * h⟩

/-- `y = [[0, -1], [1, 0]]`. -/
def gy : SL2 R := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

variable (ω) in
/-- `z = [[0, 1+ω], [ω, 0]]`. -/
def gz (h : ω ^ 2 + ω + 1 = 0) : SL2 R :=
  ⟨!![0, 1 + ω; ω, 0], by simp [det_fin_two]; linear_combination (-1 : R) * h⟩

/-- Explicit matrix of `(gx ω h)⁻¹`. -/
theorem gx_inv_coe (h : ω ^ 2 + ω + 1 = 0) : (((gx ω h)⁻¹ : SL2 R) : Matrix (Fin 2) (Fin 2) R) =
    !![1, -ω; -(1 + ω), 0] := by
  rw [SpecialLinearGroup.coe_inv]; simp [gx, adjugate_fin_two]

set_option hygiene false in
macro "sl2eq " h:term : tactic =>
  `(tactic| (
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_neg,
      SpecialLinearGroup.coe_one, SpecialLinearGroup.coe_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_succ, gx, gy, gz, E12, E21, Matrix.mul_apply, Fin.sum_univ_two,
        adjugate_fin_two] <;> wring $h))

/-- `gx³ = -1` in `SL₂`. -/
theorem gx_pow_three (h : ω ^ 2 + ω + 1 = 0) : gx ω h ^ 3 = -1 := by sl2eq h

/-- `gy² = -1` in `SL₂`. -/
theorem gy_sq (h : ω ^ 2 + ω + 1 = 0) : (gy : SL2 R) ^ 2 = -1 := by sl2eq h

/-- `gz² = -1` in `SL₂`. -/
theorem gz_sq (h : ω ^ 2 + ω + 1 = 0) : gz ω h ^ 2 = -1 := by sl2eq h

/-- `(gy gx⁻¹)³ = -1` in `SL₂`. -/
theorem gyx_cube (h : ω ^ 2 + ω + 1 = 0) : (gy * (gx ω h)⁻¹) ^ 3 = -1 := by sl2eq h

/-- `(gz gx⁻¹)³ = -1` in `SL₂`. -/
theorem gzx_cube (h : ω ^ 2 + ω + 1 = 0) : (gz ω h * (gx ω h)⁻¹) ^ 3 = -1 := by sl2eq h

/-- `(gy gz)³ = -1` in `SL₂`. -/
theorem gyz_cube (h : ω ^ 2 + ω + 1 = 0) : (gy * gz ω h) ^ 3 = -1 := by sl2eq h

/-- The elementary matrix `E12 1` is a word in `gx, gy, gz`. -/
theorem E12_one_eq (h : ω ^ 2 + ω + 1 = 0) : E12 (1 : R) = gy * gx ω h * gz ω h * gx ω h := by
  sl2eq h

/-- The elementary matrix `E12 ω` is a word in `gx, gy, gz`. -/
theorem E12_omega_eq (h : ω ^ 2 + ω + 1 = 0) :
    E12 ω = (gx ω h)⁻¹ * gy * gz ω h * gy := by sl2eq h

/-- The elementary matrix `E21 1` is a word in `gx, gy, gz`. -/
theorem E21_one_eq (h : ω ^ 2 + ω + 1 = 0) :
    E21 (1 : R) = gy * (gx ω h)⁻¹ * gz ω h * (gx ω h)⁻¹ := by sl2eq h

/-- The elementary matrix `E21 ω` is a word in `gx, gy, gz`. -/
theorem E21_omega_eq (h : ω ^ 2 + ω + 1 = 0) :
    E21 ω = gz ω h * (gx ω h)⁻¹ * gy * (gx ω h)⁻¹ := by sl2eq h

end Gen

/-- `-1` is central in `SL₂ R`. -/
theorem neg_one_mem_center {R : Type} [CommRing R] :
    (-1 : SL2 R) ∈ Subgroup.center (SL2 R) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  simp

/-- The projection of `-1` to `PSL₂ R` is trivial. -/
theorem PSL2.proj_neg_one {R : Type} [CommRing R] : PSL2.proj (-1 : SL2 R) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr neg_one_mem_center

/-- If `M ^ n = -1` in `SL₂ R` then `proj M ^ n = 1` in `PSL₂ R`. -/
theorem PSL2.proj_pow_eq_one {R : Type} [CommRing R] {M : SL2 R} {n : ℕ} (h : M ^ n = -1) :
    PSL2.proj M ^ n = 1 := by
  rw [← map_pow, h, PSL2.proj_neg_one]


/-- The chosen primitive cube root of unity in `𝓞`. -/
noncomputable def omega : 𝓞 := Classical.choose exists_omega

/-- `omega` is a root of `X² + X + 1`. -/
theorem omega_spec : omega ^ 2 + omega + 1 = 0 := (Classical.choose_spec exists_omega).1

/-- Every element of `𝓞` is `a + b ω` with `a, b ∈ ℤ`. -/
theorem omega_basis (x : 𝓞) : ∃ a b : ℤ, x = a + b * omega := by
  obtain ⟨⟨a, b⟩, h, _⟩ := (Classical.choose_spec exists_omega).2 x
  exact ⟨a, b, h⟩

/-- The generator `x` of `Γ`. -/
noncomputable def Gx : Γ := PSL2.proj (gx omega omega_spec)
/-- The generator `y` of `Γ`. -/
noncomputable def Gy : Γ := PSL2.proj (gy : SL2 𝓞)
/-- The generator `z` of `Γ`. -/
noncomputable def Gz : Γ := PSL2.proj (gz omega omega_spec)

/-- `x³ = 1` in `Γ`. -/
theorem Gx_pow : Gx ^ 3 = 1 := PSL2.proj_pow_eq_one (gx_pow_three omega_spec)
/-- `y² = 1` in `Γ`. -/
theorem Gy_pow : Gy ^ 2 = 1 := PSL2.proj_pow_eq_one (gy_sq omega_spec)
/-- `z² = 1` in `Γ`. -/
theorem Gz_pow : Gz ^ 2 = 1 := PSL2.proj_pow_eq_one (gz_sq omega_spec)
/-- `(y x⁻¹)³ = 1` in `Γ`. -/
theorem Gyx_pow : (Gy * Gx⁻¹) ^ 3 = 1 := by
  have := PSL2.proj_pow_eq_one (gyx_cube omega_spec)
  simpa [Gx, Gy] using this
/-- `(z x⁻¹)³ = 1` in `Γ`. -/
theorem Gzx_pow : (Gz * Gx⁻¹) ^ 3 = 1 := by
  have := PSL2.proj_pow_eq_one (gzx_cube omega_spec)
  simpa [Gx, Gz] using this
/-- `(y z)³ = 1` in `Γ`. -/
theorem Gyz_pow : (Gy * Gz) ^ 3 = 1 := by
  have := PSL2.proj_pow_eq_one (gyz_cube omega_spec)
  simpa [Gy, Gz] using this

/-- `x, y, z` generate `Γ` (via the Euclidean algorithm on `ℤ[ω]`). -/
theorem closure_Gxyz : Subgroup.closure ({Gx, Gy, Gz} : Set Γ) = ⊤ := by
  classical
  obtain ⟨N, hN0, hNz, hdiv⟩ := exists_euclid_norm omega omega_spec
    (Classical.choose_spec exists_omega).2
  have htop := closure_eq_top omega omega_basis N hN0 hNz hdiv
  set H := Subgroup.closure ({Gx, Gy, Gz} : Set Γ)
  have hx : Gx ∈ H := Subgroup.subset_closure (by simp)
  have hy : Gy ∈ H := Subgroup.subset_closure (by simp)
  have hz : Gz ∈ H := Subgroup.subset_closure (by simp)
  have hxi : Gx⁻¹ ∈ H := H.inv_mem hx
  have h1 : PSL2.proj (E12 (1 : 𝓞)) ∈ H := by
    rw [E12_one_eq omega_spec]
    simp only [map_mul]
    exact H.mul_mem (H.mul_mem (H.mul_mem hy hx) hz) hx
  have h2 : PSL2.proj (E12 omega) ∈ H := by
    rw [E12_omega_eq omega_spec]
    simp only [map_mul, map_inv]
    exact H.mul_mem (H.mul_mem (H.mul_mem hxi hy) hz) hy
  have h3 : PSL2.proj (E21 (1 : 𝓞)) ∈ H := by
    rw [E21_one_eq omega_spec]
    simp only [map_mul, map_inv]
    exact H.mul_mem (H.mul_mem (H.mul_mem hy hxi) hz) hxi
  have h4 : PSL2.proj (E21 omega) ∈ H := by
    rw [E21_omega_eq omega_spec]
    simp only [map_mul, map_inv]
    exact H.mul_mem (H.mul_mem (H.mul_mem hz hxi) hy) hxi
  have hle : Subgroup.closure ({E12 1, E12 omega, E21 1, E21 omega} : Set (SL2 𝓞)) ≤
      H.comap PSL2.proj := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> assumption
  rw [htop] at hle
  rw [eq_top_iff]
  intro g _
  obtain ⟨M, rfl⟩ := PSL2.proj_surjective g
  exact hle (Subgroup.mem_top M)

end AbsoluteProfiniteRigidity.Submission.D1
