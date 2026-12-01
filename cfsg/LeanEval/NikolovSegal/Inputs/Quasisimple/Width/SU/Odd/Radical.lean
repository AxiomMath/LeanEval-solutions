module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SU.Odd.Stage
public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SU.Radical

/-!
# Radical elements of `SU_{2m+1}` are products of three commutators (node `wSU-odd-radical`)

`rho v S = [ℓ(a₂), rho y *] · rho 0 Z` with `a₂ - 1` invertible (vector layer) and `rho 0 Z`
the central part, two commutators by the even-case radical pair.
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem comm_leviO_rho (hσ : IsUnitaryInvolution σ) (a : GL ι F) (v : ι → F) (S :
    Matrix ι ι F) (h) :
    ∃ (w : ι → F) (S₁ : Matrix ι ι F) (h₁ : S₁ + cj σ S₁ + vecMulVec w (fun i => σ (w i)) = 0),
      w = (dOf σ a)⁻¹ • ((a : Matrix ι ι F) *ᵥ v) + -v ∧
      leviO σ hσ a * rho σ hσ v S h * (leviO σ hσ a)⁻¹ * (rho σ hσ v S h)⁻¹ = rho σ hσ w S₁ h₁ := by
  have e := leviO_mul_rho hσ a v S h
  have e' : leviO σ hσ a * rho σ hσ v S h * (leviO σ hσ a)⁻¹ =
      rho σ hσ ((dOf σ a)⁻¹ • ((a : Matrix ι ι F) *ᵥ v)) ((a : Matrix ι ι F) * S *
        cj σ (a : Matrix ι ι F))
        (rho_cond_conj hσ _ _ (dOf_norm σ hσ a) h) := by
    rw [mul_inv_eq_iff_eq_mul]; exact e
  rw [e', rho_inv, rho_mul]
  exact ⟨_, _, _, rfl, rfl⟩

/-- Central radical elements `rho 0 Z`. -/
@[expose] noncomputable def rho0 (hσ : IsUnitaryInvolution σ) (Z : Matrix ι ι F) (h : Z + cj σ Z =
    0) :
    UHo σ ι :=
  rho σ hσ 0 Z (by simpa using h)

theorem rho0_mul (hσ : IsUnitaryInvolution σ) (X Y : Matrix ι ι F) (hX hY) :
    rho0 hσ X hX * rho0 hσ Y hY = rho0 hσ (X + Y) (by rw [cj_add]; rw [← add_add_add_comm, hX, hY,
                                                        zero_add]) := by
  unfold rho0
  rw [rho_mul]
  exact rho_congr hσ (by simp) (by ext x y; simp [vecMulVec_apply]) _ _

theorem rho0_zero (hσ : IsUnitaryInvolution σ) : rho0 hσ (0 :
    Matrix ι ι F) (by simp [cj_zero]) = 1 :=
  rho_zero_zero hσ

theorem rho0_inv (hσ : IsUnitaryInvolution σ) (X : Matrix ι ι F) (hX) :
    (rho0 hσ X hX)⁻¹ = rho0 hσ (-X) (by rw [cj_neg, ← neg_add, hX, neg_zero]) := by
  apply inv_eq_of_mul_eq_one_right
  rw [rho0_mul]
  simp only [add_neg_cancel]
  exact rho0_zero hσ

theorem leviO_rho0 (hσ : IsUnitaryInvolution σ) (a : GL ι F) (T : Matrix ι ι F) (hT) :
    leviO σ hσ a * rho0 hσ T hT * (leviO σ hσ a)⁻¹ =
      rho0 hσ ((a : Matrix ι ι F) * T * cj σ (a : Matrix ι ι F)) (by
        rw [cj_mul, cj_mul, cj_cj' hσ]
        have : cj σ T = -T := eq_neg_of_add_eq_zero_right hT
        rw [this]; simp [Matrix.mul_assoc]) := by
  have e := leviO_mul_rho hσ a 0 T (by simpa using hT)
  rw [mul_inv_eq_iff_eq_mul]
  unfold rho0
  rw [e]
  have : rho σ hσ ((dOf σ a)⁻¹ • ((a : Matrix ι ι F) *ᵥ (0 : ι → F)))
      ((a : Matrix ι ι F) * T * cj σ (a :
        Matrix ι ι F)) (rho_cond_conj hσ _ _ (dOf_norm σ hσ a) (by simpa using hT)) =
      rho σ hσ 0 ((a : Matrix ι ι F) * T * cj σ (a : Matrix ι ι F)) (by
        rw [cj_mul, cj_mul, cj_cj' hσ]
        have : cj σ T = -T := eq_neg_of_add_eq_zero_right hT
        rw [this]; simp [Matrix.mul_assoc]) :=
    rho_congr hσ (by simp) rfl _ _
  rw [this]

theorem rho0_congr (hσ : IsUnitaryInvolution σ) {X Y : Matrix ι ι F} (e : X = Y) (hX hY) :
    rho0 hσ X hX = rho0 hσ Y hY := by subst e; rfl

theorem rho0_comm (hσ : IsUnitaryInvolution σ) (a : GL ι F) (T : Matrix ι ι F) (hT : T + cj σ T = 0)
    {X : Matrix ι ι F} (hX : X = (a : Matrix ι ι F) * T * cj σ (a : Matrix ι ι F) - T) (hX') :
    leviO σ hσ a * rho0 hσ T hT * (leviO σ hσ a)⁻¹ * (rho0 hσ T hT)⁻¹ = rho0 hσ X hX' := by
  rw [leviO_rho0, rho0_inv, rho0_mul]
  exact rho0_congr hσ (by rw [hX]; abel) _ _

theorem rho0_isCommProd_two (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι)
    (Z : Matrix ι ι F) (hZ : Z + cj σ Z = 0) : Width.IsCommProd 2 (rho0 hσ Z hZ) := by
  obtain ⟨a, a', ha, ha', hS⟩ := exists_radical_pair hσ hcard
  obtain ⟨T₁, T₂, hT⟩ := hS ⟨Z, (mem_skew' σ).2 (by rw [add_comm]; exact hZ)⟩
  have hT' : Z = ((a : Matrix ι ι F) * (T₁ : Matrix ι ι F) * cj σ (a : Matrix ι ι F) - T₁) +
      ((a' : Matrix ι ι F) * (T₂ : Matrix ι ι F) * cj σ (a' : Matrix ι ι F) - T₂) := hT
  have hsk : ∀ T : skew σ ι, (T : Matrix ι ι F) + cj σ (T : Matrix ι ι F) = 0 := fun T => by
    rw [add_comm]; exact (mem_skew' σ).1 T.2
  have hX : ∀ (b : GL ι F) (T : skew σ ι),
      ((b : Matrix ι ι F) * (T : Matrix ι ι F) * cj σ (b : Matrix ι ι F) - (T : Matrix ι ι F)) +
        cj σ ((b : Matrix ι ι F) * (T : Matrix ι ι F) *
          cj σ (b : Matrix ι ι F) - (T : Matrix ι ι F)) = 0 := by
    intro b T
    have h1 := (skewConj hσ (b : Matrix ι ι F) T).2
    have h2 := (skew σ ι).sub_mem h1 T.2
    have h3 := (mem_skew' σ).1 h2
    rw [skewConj_coe] at h3
    rw [add_comm]; simpa using h3
  have : rho0 hσ Z hZ = rho0 hσ _ (hX a T₁) * rho0 hσ _ (hX a' T₂) := by
    rw [rho0_mul]; exact rho0_congr hσ hT' _ _
  rw [this]
  rw [← rho0_comm hσ a T₁ (hsk T₁) rfl (hX a T₁), ← rho0_comm hσ a' T₂ (hsk T₂) rfl (hX a' T₂)]
  exact (Width.isCommProd_one _ _).mul (Width.isCommProd_one _ _)

theorem exists_g (hσ : IsUnitaryInvolution σ) : ∃ g : F, g ≠ 0 ∧ g ≠ 1 ∧ g ^ 2 ≠ 1 := by
  obtain ⟨α, hα⟩ := hσ.exists_ne
  refine ⟨α, ?_, ?_, ?_⟩
  · rintro rfl; exact hα (map_zero σ)
  · rintro rfl; exact hα (map_one σ)
  · intro h
    have : α = 1 ∨ α = -1 := by
      have : (α - 1) * (α + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases this with rfl | rfl
    · exact hα (map_one σ)
    · exact hα (by rw [map_neg, map_one])

theorem exists_diag (hσ : IsUnitaryInvolution σ) (n : ℕ) :
    ∃ d : Fin (n + 2) → F, (∀ i, d i ≠ 1) ∧ ∏ i, d i = 1 := by
  obtain ⟨g, hg0, hg1, hg2⟩ := exists_g hσ
  have hgi : g⁻¹ ≠ 1 := by simpa using hg1
  have hgi2 : (g ^ 2)⁻¹ ≠ 1 := by simpa using hg2
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      refine ⟨![g, g⁻¹], ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hg1, hgi]
      · simp [Fin.prod_univ_succ, hg0]
    | 1, _ =>
      refine ⟨![g, g, (g ^ 2)⁻¹], ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hg1, hgi2]
      · simp [Fin.prod_univ_succ, hg0]; field_simp
    | n + 2, ih =>
      obtain ⟨d, hd, hp⟩ := ih n (by omega)
      refine ⟨Fin.cons g (Fin.cons g⁻¹ d), ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hg1
        · refine Fin.cases ?_ (fun l => ?_) j
          · simpa using hgi
          · simpa using hd l
      · rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; simp [hp, hg0]

/-- A determinant-one diagonal matrix without eigenvalue `1` and its inverse of `a - 1`. -/
theorem exists_vector_layer (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι) :
    ∃ (a : GL ι F) (N : Matrix ι ι F), (a : Matrix ι ι F).det = 1 ∧
      ((a : Matrix ι ι F) - 1) * N = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 2 := ⟨Fintype.card ι - 2, by omega⟩
  obtain ⟨d, hd1, hdp⟩ := exists_diag hσ m
  let e : ι ≃ Fin (m + 2) := Fintype.equivOfCardEq (by simp [hm])
  let d' : ι → F := fun i => d (e i)
  have hd'1 : ∀ i, d' i ≠ 1 := fun i => hd1 _
  have hprod : ∏ i, d' i = 1 := by
    rw [show (∏ i, d' i) = ∏ i, d (e i) from rfl, Equiv.prod_comp e d]; exact hdp
  have hdet : (diagonal d').det = 1 := by rw [det_diagonal, hprod]
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (diagonal d') (by rw [hdet]; exact one_ne_zero),
    diagonal (fun i => (d' i - 1)⁻¹), hdet, ?_⟩
  change (diagonal d' - 1) * _ = 1
  have : diagonal d' - 1 = diagonal (fun i => d' i - 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply, hij, Matrix.one_apply]
  rw [this, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  exact mul_inv_cancel₀ (sub_ne_zero.2 (hd'1 i))

theorem rho_isCommProd_three (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι)
    (v : ι → F) (S : Matrix ι ι F) (h : S + cj σ S + vecMulVec v (fun i => σ (v i)) = 0) :
    Width.IsCommProd 3 (rho σ hσ v S h) := by
  obtain ⟨a, N, hdet, hN⟩ := exists_vector_layer hσ hcard
  obtain ⟨Sy, hSy⟩ := exists_lift hσ (N *ᵥ v)
  obtain ⟨w, S₁, h₁, hw, hc⟩ := comm_leviO_rho hσ a (N *ᵥ v) Sy hSy
  have hd1 : dOf σ a = 1 := by simp [dOf, hdet]
  have hwv : w = v := by
    rw [hw, hd1, inv_one, one_smul, Matrix.mulVec_mulVec]
    have h2 : (a : Matrix ι ι F) * N = 1 + N := by
      have := hN
      rw [sub_mul, one_mul] at this
      rw [← this]; abel
    rw [h2, Matrix.add_mulVec, Matrix.one_mulVec]; abel
  have h₁' : S₁ + cj σ S₁ + vecMulVec v (fun i => σ (v i)) = 0 := hwv ▸ h₁
  have hc' : leviO σ hσ a * rho σ hσ (N *ᵥ v) Sy hSy * (leviO σ hσ a)⁻¹ *
    (rho σ hσ (N *ᵥ v) Sy hSy)⁻¹ =
      rho σ hσ v S₁ h₁' := hc.trans (rho_congr hσ hwv rfl _ _)
  have hZ : (S - S₁) + cj σ (S - S₁) = 0 := by
    rw [cj_sub]
    have : (S - S₁) + (cj σ S - cj σ S₁) = (S + cj σ S + vecMulVec v (fun i => σ (v i))) -
        (S₁ + cj σ S₁ + vecMulVec v (fun i => σ (v i))) := by abel
    rw [this, h, h₁', sub_zero]
  have hfac : rho σ hσ v S h = rho σ hσ v S₁ h₁' * rho0 hσ (S - S₁) hZ := by
    unfold rho0
    rw [rho_mul]
    exact rho_congr hσ (by simp) (by ext x y; simp [vecMulVec_apply]) _ _
  rw [hfac, ← hc']
  exact (Width.isCommProd_one _ _).mul (rho0_isCommProd_two hσ hcard _ hZ)

end NikolovSegal.Quasisimple.Width.SU
