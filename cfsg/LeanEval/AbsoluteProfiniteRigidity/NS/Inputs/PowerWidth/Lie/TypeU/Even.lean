module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Main

/-!
# `SU_{2m}`: `q`-power width of the hyperbolic unitary group `UH σ ι` (node `pw-lie-u`, helper `Even`)

Port of `Width/SU/{Radical,Levi,Main}.lean` with `IsPowProd` instead of `IsCommProd`: a commutator
`[ℓ, x] = ℓ · (x ℓ⁻¹ x⁻¹)` with `ℓ` in the image of the homomorphism `leviSL : SL_ι(F) → UH` is a
product of `2 · 32` `q`-th powers (`PowWidthLE (SL_ι F) q 32`).
Radical elements: `128`; Levi torus (5 radical elements): `640`; Levi: `32 + 640`; total `1056`.
-/

public section

namespace NikolovSegal.PowerWidth.UPow

open Matrix CFSG.ClassicalGroups.Unitary NikolovSegal.Quasisimple.Width.SU

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A commutator with an entry of width 32 has width 64. -/
theorem pow_two_comm {G : Type*} [Group G] {q : ℕ} {l x : G} (hl : IsPowProd q 32 l) :
    IsPowProd q 64 (l * x * l⁻¹ * x⁻¹) := by
  have h2 : IsPowProd q 32 (x * l⁻¹ * x⁻¹) := hl.inv.conj x
  have := hl.mul h2
  simpa [mul_assoc] using this

/-- `ℓ(a)` for `a ∈ SL_ι(F)` has width 32. -/
theorem levi_pow_det (hσ : IsUnitaryInvolution σ) (q : ℕ)
    (hSL : PowWidthLE (SpecialLinearGroup ι F) q 32) (a : GL ι F)
    (hdet : (a : Matrix ι ι F).det = 1)
    (h : σ (a : Matrix ι ι F).det = (a : Matrix ι ι F).det) :
    IsPowProd q 32 (levi hσ a h) := by
  have := (hSL ⟨(a : Matrix ι ι F), hdet⟩).map (leviSL hσ)
  have e : leviSL hσ ⟨(a : Matrix ι ι F), hdet⟩ = levi hσ a h := by
    show levi hσ (Matrix.SpecialLinearGroup.toGL ⟨(a : Matrix ι ι F), hdet⟩) h = levi hσ a h
    have hE : (Matrix.SpecialLinearGroup.toGL ⟨(a : Matrix ι ι F), hdet⟩ : GL ι F) = a :=
      Units.ext rfl
    exact levi_congr hσ hE _ _
  rwa [e] at this

theorem uPl_pow (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι) (q : ℕ)
    (hSL : PowWidthLE (SpecialLinearGroup ι F) q 32) (S : skew σ ι) :
    IsPowProd q 128 (uPl σ S) := by
  obtain ⟨a, a', ha, ha', hS⟩ := exists_radical_pair hσ hcard
  obtain ⟨T₁, T₂, hT⟩ := hS S
  have hS' : S = (skewConj hσ (a : Matrix ι ι F) T₁ - T₁) + (skewConj hσ (a' : Matrix ι ι F) T₂ - T₂) :=
    Subtype.ext (by simpa using hT)
  have e1 := comm_levi_uPl hσ a (det_one_iff_aux ha) T₁
  have e2 := comm_levi_uPl hσ a' (det_one_iff_aux ha') T₂
  have : uPl σ S = uPl σ (skewConj hσ (a : Matrix ι ι F) T₁ - T₁) *
      uPl σ (skewConj hσ (a' : Matrix ι ι F) T₂ - T₂) := by
    rw [uPl_mul, ← hS']
  rw [this, ← e1, ← e2]
  exact (pow_two_comm (levi_pow_det hσ q hSL a ha _)).mul (pow_two_comm (levi_pow_det hσ q hSL a' ha' _))
    |>.mono (by norm_num)

theorem lMi_pow (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι) (q : ℕ)
    (hSL : PowWidthLE (SpecialLinearGroup ι F) q 32) (T : skew σ ι) :
    IsPowProd q 128 (lMi σ T) := by
  obtain ⟨a, a', ha, ha', hS⟩ := exists_radical_pair hσ hcard
  obtain ⟨T₁, T₂, hT⟩ := hS T
  have hS' : T = (skewConj hσ (a : Matrix ι ι F) T₁ - T₁) + (skewConj hσ (a' : Matrix ι ι F) T₂ - T₂) :=
    Subtype.ext (by simpa using hT)
  have key : ∀ (b : GL ι F), (b : Matrix ι ι F).det = 1 → ∀ X : skew σ ι,
      IsPowProd q 64 (lMi σ (skewConj hσ (b : Matrix ι ι F) X - X)) := by
    intro b hb X
    have hdet : (((cjUnit σ b)⁻¹ : GL ι F) : Matrix ι ι F).det = 1 := by
      have h1 : (((cjUnit σ b)⁻¹ : GL ι F) : Matrix ι ι F).det *
          ((cjUnit σ b : GL ι F) : Matrix ι ι F).det = 1 := by
        rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
      have h2 : ((cjUnit σ b : GL ι F) : Matrix ι ι F).det = 1 := by
        rw [cjUnit_coe, det_cj, hb, map_one]
      rwa [h2, mul_one] at h1
    have e := comm_levi_lMi hσ ((cjUnit σ b)⁻¹) (det_one_iff_aux hdet) X
    have h2 : skewConj' hσ ((((cjUnit σ b)⁻¹)⁻¹ : GL ι F) : Matrix ι ι F) X =
        skewConj hσ (b : Matrix ι ι F) X := by
      apply Subtype.ext
      rw [skewConj'_coe, skewConj_coe, inv_inv, cjUnit_coe, cj_cj' hσ]
    rw [h2] at e
    rw [← e]
    exact pow_two_comm (levi_pow_det hσ q hSL _ hdet _)
  have : lMi σ T = lMi σ (skewConj hσ (a : Matrix ι ι F) T₁ - T₁) *
      lMi σ (skewConj hσ (a' : Matrix ι ι F) T₂ - T₂) := by
    rw [lMi_mul, ← hS']
  rw [this]
  exact ((key a ha T₁).mul (key a' ha' T₂)).mono (by norm_num)

theorem levi_torus_pow (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι) (q : ℕ)
    (hSL : PowWidthLE (SpecialLinearGroup ι F) q 32) (i : ι)
    (δ : Fˣ) (hδ : σ δ = δ)
    (h : σ ((torusUnit i δ : GL ι F) : Matrix ι ι F).det =
      ((torusUnit i δ : GL ι F) : Matrix ι ι F).det) :
    IsPowProd q 640 (levi hσ (torusUnit i δ) h) := by
  obtain ⟨τ, hτ0, hτ⟩ := hσ.exists_traceZero
  have hστ : σ τ = -τ := by linear_combination hτ
  have hδ0 : (δ : F) ≠ 0 := δ.ne_zero
  set s : F := -(δ : F) * τ with hs
  set s' : F := τ with hs'
  have hs0 : s ≠ 0 := mul_ne_zero (neg_ne_zero.2 hδ0) hτ0
  have hσs : σ s = -s := by rw [hs, map_mul, map_neg, hδ, hστ]; ring
  have hσs' : σ s' = -s' := hστ
  have hσss : σ (s + s') = -(s + s') := by rw [map_add, hσs, hσs']; ring
  have hσt : σ (-s⁻¹) = -(-s⁻¹) := by rw [map_neg, map_inv₀, hσs]; simp
  have hσt' : σ (-s'⁻¹) = -(-s'⁻¹) := by rw [map_neg, map_inv₀, hσs']; simp
  have key : levi hσ (torusUnit i δ) h =
      uPl σ (skewE σ i s hσs) * lMi σ (skewE σ i (-s⁻¹) hσt) *
        uPl σ (skewE σ i (s + s') hσss) * lMi σ (skewE σ i (-s'⁻¹) hσt') *
          uPl σ (skewE σ i s' hσs') := by
    apply UH.ext_mat
    simp only [UH.mat_mul, levi_mat, leviMat_torus hσ i δ hδ, uPl_skewE, lMi_skewE, plane_mul]
    congr 1
    ext a b
    have hs'0 : s' ≠ 0 := hτ0
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> first | ring | (rw [hs]; ring)
  rw [key]
  exact (((((uPl_pow hσ hcard q hSL _).mul (lMi_pow hσ hcard q hSL _)).mul
    (uPl_pow hσ hcard q hSL _)).mul (lMi_pow hσ hcard q hSL _)).mul
    (uPl_pow hσ hcard q hSL _)).mono (by norm_num)

theorem levi_pow (hσ : IsUnitaryInvolution σ) (hcard : 3 ≤ Fintype.card ι) (q : ℕ)
    (hSL : PowWidthLE (SpecialLinearGroup ι F) q 32) (a : GL ι F)
    (h : σ (a : Matrix ι ι F).det = (a : Matrix ι ι F).det) :
    IsPowProd q 672 (levi hσ a h) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := hne
  have hdet0 : (a : Matrix ι ι F).det ≠ 0 := by
    intro h0
    exact ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero h0
  set δ : Fˣ := Units.mk0 _ hdet0 with hδdef
  have hδ : σ δ = δ := by simpa [hδdef] using h
  set a₀ : GL ι F := a * (torusUnit i δ)⁻¹ with ha₀
  have hdetT : ((torusUnit i δ : GL ι F) : Matrix ι ι F).det = δ := det_torusUnit i δ
  have hdet₀ : (a₀ : Matrix ι ι F).det = 1 := by
    have h1 : (((torusUnit i δ)⁻¹ : GL ι F) : Matrix ι ι F).det * δ = 1 := by
      rw [← hdetT, ← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    rw [ha₀, Units.val_mul, det_mul]
    have h2 : (((torusUnit i δ)⁻¹ : GL ι F) : Matrix ι ι F).det = (δ : F)⁻¹ :=
      eq_inv_of_mul_eq_one_left h1
    rw [h2]; exact mul_inv_cancel₀ hdet0
  have hTσ : σ ((torusUnit i δ : GL ι F) : Matrix ι ι F).det =
      ((torusUnit i δ : GL ι F) : Matrix ι ι F).det := by rw [hdetT, hδ]
  have h₀σ : σ (a₀ : Matrix ι ι F).det = (a₀ : Matrix ι ι F).det := by rw [hdet₀, map_one]
  have hfac : levi hσ a h = levi hσ a₀ h₀σ * levi hσ (torusUnit i δ) hTσ := by
    rw [← levi_mul hσ a₀ _ h₀σ hTσ (by
      rw [show a₀ * torusUnit i δ = a by rw [ha₀, inv_mul_cancel_right]]; exact h)]
    exact levi_congr hσ (by rw [ha₀, inv_mul_cancel_right]) _ _
  rw [hfac]
  have h1 := levi_pow_det hσ q hSL a₀ hdet₀ h₀σ
  have h2 := levi_torus_pow hσ (by omega) q hSL i δ hδ hTσ
  exact (h1.mul h2).mono (by norm_num)

theorem UH_pow (hσ : IsUnitaryInvolution σ) (hcard : 3 ≤ Fintype.card ι) (q : ℕ)
    (hSL : PowWidthLE (SpecialLinearGroup ι F) q 32) : PowWidthLE (UH σ ι) q 1056 := by
  intro g
  obtain ⟨a, h, S₁, T, S₂, rfl⟩ := bruhat hσ g
  have h1 := levi_pow hσ hcard q hSL a h
  have h2 := uPl_pow hσ (by omega) q hSL S₁
  have h3 := lMi_pow hσ (by omega) q hSL T
  have h4 := uPl_pow hσ (by omega) q hSL S₂
  exact (((h1.mul h2).mul h3).mul h4).mono (by norm_num)

end NikolovSegal.PowerWidth.UPow
