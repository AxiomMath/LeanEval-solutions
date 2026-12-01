module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Model
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.RadPairConc

/-!
# Radical elements are commutators (node `wSU-radical`)

`[ℓ(a), u(T)] = u(a T a* − T)` and `[ℓ((a*)⁻¹)… , l(T)] = l(a T a* − T)`.  So it suffices to find
`a, a' ∈ SL_ι(F)` with: every skew-hermitian `S` is `Φ_a(T₁) + Φ_{a'}(T₂)`, `Φ_a T = a T a* − T`,
`T_i` skew-hermitian.

Construction (uniform in the field, including `F₄`): `b = [[0,-1],[1,-α]]` with `σ α ≠ α` (so
`det b = 1`, `α + 2 ≠ 0`); `a = I_k ⊗ b ⊕ 1_e` (`2k + e = |ι|`, `e ∈ {0,1}`, pad coordinate `p`),
`a' = ` same with the pad at another coordinate `p'`.  `Φ_a` kills only `E_{pp}`: on 2×2 blocks
`Φ_b T = 0 ⇒ T = 0` is a linear system (use `σα ≠ α`), on (block, pad) it is `(b−1)T`, `det(b−1)=α+2`.
`Φ̃_a T = Φ_a T + T_{pp}E_{pp}` is an injective `*`-compatible endomorphism of a finite-dimensional
space, hence bijective, and then preimages of skew-hermitian matrices are skew-hermitian.
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- (`wSU-rad-pair`) Two determinant-one matrices whose `Φ`-images cover all skew-hermitian
matrices. -/
theorem exists_radical_pair (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι) :
    ∃ a a' : GL ι F, (a : Matrix ι ι F).det = 1 ∧ (a' : Matrix ι ι F).det = 1 ∧
      ∀ S : skew σ ι, ∃ T₁ T₂ : skew σ ι, (S : Matrix ι ι F) =
        ((skewConj hσ (a : Matrix ι ι F) T₁ : Matrix ι ι F) - T₁) +
          ((skewConj hσ (a' : Matrix ι ι F) T₂ : Matrix ι ι F) - T₂) := by
  obtain ⟨a, a', ha, ha', h⟩ := radPair_of_card hσ hcard
  refine ⟨a, a', ha, ha', fun S => ?_⟩
  obtain ⟨T₁, T₂, h1, h2, hE⟩ := h S S.2
  exact ⟨⟨T₁, h1⟩, ⟨T₂, h2⟩, hE⟩

/-- `cj a` as a unit. -/
@[expose] noncomputable def cjUnit (σ : F ≃+* F) (a : GL ι F) : GL ι F :=
  ⟨cj σ (a : Matrix ι ι F), cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F),
    by rw [← cj_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, cj_one],
    by rw [← cj_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, cj_one]⟩

theorem cjUnit_coe (σ : F ≃+* F) (a : GL ι F) :
    ((cjUnit σ a : GL ι F) : Matrix ι ι F) = cj σ (a : Matrix ι ι F) := rfl

theorem det_one_iff_aux {a : GL ι F} (h : (a : Matrix ι ι F).det = 1) :
    σ (a : Matrix ι ι F).det = (a : Matrix ι ι F).det := by rw [h, map_one]

/-- (`wSU-rad-upper`) `u(S)` is a product of two commutators. -/
theorem uPl_isCommProd_two (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι)
    (S : skew σ ι) : Width.IsCommProd 2 (uPl σ S) := by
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
  exact (Width.isCommProd_one _ _).mul (Width.isCommProd_one _ _)

/-- (`wSU-rad-lower`) `l(T)` is a product of two commutators. -/
theorem lMi_isCommProd_two (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι)
    (T : skew σ ι) : Width.IsCommProd 2 (lMi σ T) := by
  obtain ⟨a, a', ha, ha', hS⟩ := exists_radical_pair hσ hcard
  obtain ⟨T₁, T₂, hT⟩ := hS T
  have hS' : T = (skewConj hσ (a : Matrix ι ι F) T₁ - T₁) + (skewConj hσ (a' : Matrix ι ι F) T₂ - T₂) :=
    Subtype.ext (by simpa using hT)
  have key : ∀ (b : GL ι F), (b : Matrix ι ι F).det = 1 → ∀ X : skew σ ι,
      Width.IsCommProd 1 (lMi σ (skewConj hσ (b : Matrix ι ι F) X - X)) := by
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
    exact Width.isCommProd_one _ _
  have : lMi σ T = lMi σ (skewConj hσ (a : Matrix ι ι F) T₁ - T₁) *
      lMi σ (skewConj hσ (a' : Matrix ι ι F) T₂ - T₂) := by
    rw [lMi_mul, ← hS']
  rw [this]
  exact (key a ha T₁).mul (key a' ha' T₂)

end NikolovSegal.Quasisimple.Width.SU
