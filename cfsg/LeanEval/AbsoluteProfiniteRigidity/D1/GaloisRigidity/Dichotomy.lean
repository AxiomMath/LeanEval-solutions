module

public import LeanEval.AbsoluteProfiniteRigidity.D1.GaloisRigidity.Generation
public import LeanEval.AbsoluteProfiniteRigidity.D1.GaloisRigidity.Linear
public import LeanEval.AbsoluteProfiniteRigidity.D1.GaloisRigidity.Sigma
public import LeanEval.AbsoluteProfiniteRigidity.D1.GaloisRigidity.Finite

/-!
# D1 node GR: assembly of `galois_rigid`

Blueprint node D1.a (Theorem 6.1), assembly. Paper: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and
hyperbolic geometry*, Ann. of Math. 192 (2020).

Main results: `dichotomy`, `galois_rigid'`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Matrix

section
variable {k : Type} [Field k]

/-- The embedding `σ` sends `gx` to `nfX T`. -/
theorem sigma_gx (T : k) (hT : T ^ 2 - T + 1 = 0) (ha : (T - 1) ^ 2 + (T - 1) + 1 = 0) :
    SpecialLinearGroup.map (sigmaOf (T - 1) ha) (gx omega omega_spec) = nfX T hT := by
  apply Subtype.ext
  ext i j; simp only [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, map_apply]
  fin_cases i <;> fin_cases j <;>
    simp [gx, nfX, sigmaOf_omega] <;> ring

/-- The embedding `σ` fixes `gy`. -/
theorem sigma_gy (a : k) (ha : a ^ 2 + a + 1 = 0) :
    SpecialLinearGroup.map (sigmaOf a ha) (gy : SL2 𝓞) = gy := by
  apply Subtype.ext
  ext i j; simp only [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, map_apply]
  fin_cases i <;> fin_cases j <;>
    simp [gy]

/-- The embedding `σ` sends `gz` to `nfZ 0 T (T-1)`. -/
theorem sigma_gz (T : k) (hd : -(0 : k) ^ 2 - T * (T - 1) = 1)
    (ha : (T - 1) ^ 2 + (T - 1) + 1 = 0) :
    SpecialLinearGroup.map (sigmaOf (T - 1) ha) (gz omega omega_spec) = nfZ 0 T (T - 1) hd := by
  apply Subtype.ext
  ext i j; simp only [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, map_apply]
  fin_cases i <;> fin_cases j <;>
    simp [gz, nfZ, sigmaOf_omega] <;> ring


/-- A trace-zero `SL₂` matrix squares to `-1`. -/
theorem sq_of_tr_zero (M : SL2 k) (h : tr2 M = 0) : M * M = -1 := by
  have hd := det2 M
  have ht : (M : Matrix (Fin 2) (Fin 2) k) 0 0 + (M : Matrix (Fin 2) (Fin 2) k) 1 1 = 0 := h
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> grind

/-- A trace-zero `SL₂` matrix projects to an element of order dividing `2`. -/
theorem proj_sq_eq_one (M : SL2 k) (h : tr2 M = 0) : PSL2.proj M ^ 2 = 1 := by
  rw [← map_pow, pow_two, sq_of_tr_zero M h, PSL2.proj_neg_one]

/-- An element of `PSL₂ k` of order `3` lifts to an `SL₂` matrix of trace `1`. -/
theorem lift_tr_one [CharZero k] (X : PSL2 k) (h3 : X ^ 3 = 1) (h1 : X ≠ 1) :
    ∃ A : SL2 k, PSL2.proj A = X ∧ tr2 A = 1 := by
  obtain ⟨A0, rfl⟩ := PSL2.proj_surjective X
  rcases cube_dich A0 h3 with hs | ht
  · exact absurd (isSc_proj A0 hs) h1
  · have : tr2 A0 = 1 ∨ tr2 A0 = -1 := by
      have : (tr2 A0 - 1) * (tr2 A0 + 1) = 0 := by linear_combination ht
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (by linear_combination h)
    rcases this with h | h
    · exact ⟨A0, rfl, h⟩
    · refine ⟨-A0, ?_, ?_⟩
      · exact (QuotientGroup.eq.mpr (by simpa using (Subgroup.inv_mem _ neg_one_mem_center : _)))
      · unfold tr2 at h ⊢
        simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply]
        linear_combination -h

/-- `proj (-A) = proj A`. -/
theorem proj_neg_eq (A : SL2 k) : PSL2.proj (-A) = PSL2.proj A := by
  have : (-A) = (-1 : SL2 k) * A := by
    apply Subtype.ext; simp
  rw [this, map_mul, PSL2.proj_neg_one, one_mul]

/-- `tr (-A) = - tr A`. -/
theorem tr2_neg (A : SL2 k) : tr2 (-A) = - tr2 A := by
  unfold tr2
  simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply]
  ring

/-- Lifting the relation between `X` of order `3` and `Y` of order `2` with `(Y X⁻¹)³ = 1` to traces
  `tr B = 0`, `tr (B A⁻¹) = 1`. -/
theorem lift_rel [CharZero k] (X Y : PSL2 k) (A : SL2 k) (hX3 : X ^ 3 = 1) (hX1 : X ≠ 1)
    (hY2 : Y ^ 2 = 1) (hY1 : Y ≠ 1) (hYX : (Y * X⁻¹) ^ 3 = 1) (hA : PSL2.proj A = X)
    (htA : tr2 A = 1) : ∃ B : SL2 k, PSL2.proj B = Y ∧ tr2 B = 0 ∧ tr2 (B * A⁻¹) = 1 := by
  obtain ⟨B0, rfl⟩ := PSL2.proj_surjective Y
  have hB0 : tr2 B0 = 0 := by
    rcases sq_dich B0 hY2 with hs | ht
    · exact absurd (isSc_proj B0 hs) hY1
    · exact ht
  have hne : PSL2.proj B0 * (PSL2.proj A)⁻¹ ≠ 1 := by
    intro h
    rw [hA] at h
    have hYeq : PSL2.proj B0 = X := mul_inv_eq_one.mp h
    apply hX1
    rw [hYeq] at hY2
    calc X = X ^ 3 * (X ^ 2)⁻¹ := by group
      _ = 1 := by rw [hX3, hY2]; simp
  have h3 : PSL2.proj (B0 * A⁻¹) ^ 3 = 1 := by rw [map_mul, map_inv, hA]; exact hYX
  rcases cube_dich (B0 * A⁻¹) h3 with hs | ht
  · have h' := isSc_proj _ hs
    rw [map_mul, map_inv] at h'
    exact absurd h' hne
  · have : tr2 (B0 * A⁻¹) = 1 ∨ tr2 (B0 * A⁻¹) = -1 := by
      have : (tr2 (B0 * A⁻¹) - 1) * (tr2 (B0 * A⁻¹) + 1) = 0 := by linear_combination ht
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (by linear_combination h)
    rcases this with h | h
    · exact ⟨B0, rfl, hB0, h⟩
    · refine ⟨-B0, proj_neg_eq B0, by rw [tr2_neg, hB0]; ring, ?_⟩
      rw [neg_mul, tr2_neg, h]; ring

/-- For distinct involutions `Y, Z` with `(YZ)³ = 1`, lifts satisfy `tr (BC) = ±1`. -/
theorem lift_pair [CharZero k] (Y Z : PSL2 k) (B C : SL2 k) (hB : PSL2.proj B = Y)
    (hC : PSL2.proj C = Z) (hY2 : Y ^ 2 = 1) (hyz : (Y * Z) ^ 3 = 1) (hne : Y ≠ Z) :
    tr2 (B * C) = 1 ∨ tr2 (B * C) = -1 := by
  have h3 : PSL2.proj (B * C) ^ 3 = 1 := by rw [map_mul, hB, hC]; exact hyz
  rcases cube_dich (B * C) h3 with hs | ht
  · exfalso
    have h' := isSc_proj _ hs
    rw [map_mul, hB, hC] at h'
    apply hne
    have : Z = Y⁻¹ := eq_inv_of_mul_eq_one_right h'
    rw [this]
    have : Y * Y = 1 := by rw [← pow_two]; exact hY2
    exact (inv_eq_of_mul_eq_one_right this).symm
  · have : (tr2 (B * C) - 1) * (tr2 (B * C) + 1) = 0 := by linear_combination ht
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)

end

section Fin
variable {G : Type} [Group G]

/-- If a subset lies in the closure of a set generating a finite group, it generates a finite group.
  -/
theorem finite_closure_of_subset (S S' : Set G) (h : S ⊆ Subgroup.closure S')
    (hfin : Finite (Subgroup.closure S')) : Finite (Subgroup.closure S) := by
  have hle : Subgroup.closure S ≤ Subgroup.closure S' := by
    rw [Subgroup.closure_le]; exact h
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

end Fin

/-- The image of `f : Γ → H` is generated by `f Gx, f Gy, f Gz`. -/
theorem range_eq_closure {H : Type} [Group H] (f : Γ →* H) :
    f.range = Subgroup.closure ({f Gx, f Gy, f Gz} : Set H) := by
  rw [MonoidHom.range_eq_map, ← closure_Gxyz, MonoidHom.map_closure]
  congr 1
  simp [Set.image_insert_eq]

/-- A not virtually solvable representation has infinite image of the generators. -/
theorem nvs_not_finite {H : Type} [Group H] (f : Γ →* H) (hf : NVS f) :
    ¬ Finite (Subgroup.closure ({f Gx, f Gy, f Gz} : Set H)) := by
  intro hfin
  rw [← range_eq_closure] at hfin
  have h : Finite f.range := hfin
  have hfi : (⊥ : Subgroup f.range).FiniteIndex := Subgroup.finiteIndex_of_finite
  have hs : Group.IsSolvable (⊥ : Subgroup f.range) := inferInstance
  exact hf ⊥ hfi hs

section Main
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- Dichotomy: the image of a representation `Γ → PSL₂ k` is either finite or conjugate to a Galois
  conjugate of the inclusion. -/
theorem dichotomy (f : Γ →* PSL2 k) :
    Finite (Subgroup.closure ({f Gx, f Gy, f Gz} : Set (PSL2 k))) ∨
      ∃ (σ : 𝓞 →+* k) (g : PSL2 k), ∀ γ, f γ = g * PSL2.map σ γ * g⁻¹ := by
  set X := f Gx with hXdef
  set Y := f Gy with hYdef
  set Z := f Gz with hZdef
  have hX3 : X ^ 3 = 1 := by rw [hXdef, ← map_pow, Gx_pow, map_one]
  have hY2 : Y ^ 2 = 1 := by rw [hYdef, ← map_pow, Gy_pow, map_one]
  have hZ2 : Z ^ 2 = 1 := by rw [hZdef, ← map_pow, Gz_pow, map_one]
  have hYX : (Y * X⁻¹) ^ 3 = 1 := by
    rw [hYdef, hXdef, ← map_inv, ← map_mul, ← map_pow, Gyx_pow, map_one]
  have hZX : (Z * X⁻¹) ^ 3 = 1 := by
    rw [hZdef, hXdef, ← map_inv, ← map_mul, ← map_pow, Gzx_pow, map_one]
  have hYZ : (Y * Z) ^ 3 = 1 := by
    rw [hYdef, hZdef, ← map_mul, ← map_pow, Gyz_pow, map_one]
  by_cases h1 : X = 1
  · left
    refine finite_closure_of_subset _ {Y, Z} ?_ (finite_closure_S3 Y Z hY2 hZ2 hYZ)
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · rw [h1]; exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
  by_cases h2 : Y = 1
  · left
    refine finite_closure_of_subset _ {X, Z} ?_ (finite_closure_A4 X Z hX3 hZ2 hZX)
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact Subgroup.subset_closure (by simp)
    · rw [h2]; exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp)
  by_cases h3 : Z = 1
  · left
    refine finite_closure_of_subset _ {X, Y} ?_ (finite_closure_A4 X Y hX3 hY2 hYX)
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · rw [h3]; exact Subgroup.one_mem _
  by_cases h4 : Y = Z
  · left
    refine finite_closure_of_subset _ {X, Y} ?_ (finite_closure_A4 X Y hX3 hY2 hYX)
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · rw [← h4]; exact Subgroup.subset_closure (by simp)
  obtain ⟨A, hA, htA⟩ := lift_tr_one X hX3 h1
  obtain ⟨B, hB, htB, htBA⟩ := lift_rel X Y A hX3 h1 hY2 h2 hYX hA htA
  obtain ⟨C, hC, htC, htCA⟩ := lift_rel X Z A hX3 h1 hZ2 h3 hZX hA htA
  rcases lift_pair Y Z B C hB hC hY2 hYZ h4 with hBC | hBC
  · -- tr (BC) = 1: Galois conjugates
    right
    obtain ⟨T, hT, hd, g, hgA, hgB, hgC⟩ := triple_nf A B C htA htB htC htBA htCA hBC
    have ha : (T - 1) ^ 2 + (T - 1) + 1 = 0 := by linear_combination hT
    set σ := sigmaOf (T - 1) ha with hσ
    refine ⟨σ, PSL2.proj g⁻¹, ?_⟩
    have key : ∀ (M N : SL2 k) (Q : SL2 𝓞), g * M * g⁻¹ = SpecialLinearGroup.map σ Q →
        PSL2.proj M = PSL2.proj g⁻¹ * PSL2.map σ (PSL2.proj Q) * (PSL2.proj g⁻¹)⁻¹ := by
      intro M N Q h
      have : M = g⁻¹ * SpecialLinearGroup.map σ Q * g := by
        rw [← h]; group
      rw [this, PSL2.map_proj]
      simp [map_mul, map_inv]
    have eX : f Gx = PSL2.proj g⁻¹ * PSL2.map σ Gx * (PSL2.proj g⁻¹)⁻¹ := by
      have := key A A (gx omega omega_spec) (by rw [hgA, sigma_gx T hT ha])
      rw [hA] at this
      exact this
    have eY : f Gy = PSL2.proj g⁻¹ * PSL2.map σ Gy * (PSL2.proj g⁻¹)⁻¹ := by
      have := key B B gy (by rw [hgB, sigma_gy])
      rw [hB] at this
      exact this
    have eZ : f Gz = PSL2.proj g⁻¹ * PSL2.map σ Gz * (PSL2.proj g⁻¹)⁻¹ := by
      have := key C C (gz omega omega_spec) (by rw [hgC, sigma_gz T hd ha])
      rw [hC] at this
      exact this
    let φ : Γ →* PSL2 k := (MulAut.conj (PSL2.proj g⁻¹)).toMonoidHom.comp (PSL2.map σ)
    have hfφ : ∀ γ, f γ = φ γ := by
      intro γ
      have hmem : γ ∈ Subgroup.closure ({Gx, Gy, Gz} : Set Γ) := by
        rw [closure_Gxyz]; exact Subgroup.mem_top γ
      refine MonoidHom.eqOn_closure (f := f) (g := φ) ?_ hmem
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact eX
      · exact eY
      · exact eZ
    intro γ
    rw [hfφ]; rfl
  · -- tr (BC) = -1: the icosahedral quotient
    left
    have htr := classify_neg A B C htA htB htC htBA htCA hBC
    have hr : (X * Y * X * Z) ^ 2 = 1 := by
      have := proj_sq_eq_one (A * B * A * C) htr
      rw [map_mul, map_mul, map_mul, hA, hB, hC] at this
      exact this
    exact finite_closure_A5 X Y Z hX3 hY2 hZ2 hYX hZX hYZ hr

/-- Galois rigidity of `Γ` (internal form): a not virtually solvable representation into `PSL₂ k` is
  a conjugate of `PSL2.map σ`. -/
theorem galois_rigid' (f : Γ →* PSL2 k) (hf : NVS f) :
    ∃ (σ : 𝓞 →+* k) (g : PSL2 k), ∀ γ, f γ = g * PSL2.map σ γ * g⁻¹ := by
  rcases dichotomy f with h | h
  · exact absurd h (nvs_not_finite f hf)
  · exact h

end Main

end AbsoluteProfiniteRigidity.Submission.D1
