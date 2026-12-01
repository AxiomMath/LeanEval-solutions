module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.FamilySUBasic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.PSU

/-!
# Forms families: automorphisms of `PSU_n(q)` are semilinear

`BLUEPRINT-MSForms.md` §4 (`AutSemilinear` for `StatedSU`).

Corpus: `unitary_prime_form_full_semilinear_realization` (used in the Nikolov–Segal development's
`NS/Inputs/Quasisimple/LargeField/AutForm/PSU.lean`, `af_psu_std_form`): every automorphism of
`primeFormP h 1` (the identity-Gram unitary model) is `primeFormConjHom A * primeFormFieldHom φ`.
Transport to `StatedProj (StatedSU n q K)` (corpus: `primeFormP h 1 ≃* unitaryPSU h n`; grep the
bridge to `StatedSU`, e.g. `SQTK.typeTwistedAGroupEquivStatedProj`,
`CFSG/LocalAnalysis/QuasithinUnique/SQTK/UnitaryTauCeti.lean`).

Main result: `statedSU_autSemilinear`, every automorphism of `PSU_n(q)` is induced by a semilinear
conjugation (the automorphism structure of the classical groups, Kleidman–Liebeck, ch. 2).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
  CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher

variable (n p f : ℕ) (K : Type) [Field K] [Fact p.Prime] [CharP K p]

/-- The unitary field data attached to `|K| = (p^f)^2`. -/
theorem suAut_fieldData [Fintype K] (hK : Fintype.card K = (p ^ f) ^ 2) (hf : 1 ≤ f) :
    UnitaryFieldData p f K :=
  ⟨Fact.out, hf, by rw [Nat.card_eq_fintype_card, hK, ← pow_mul, mul_comm]⟩

variable {p f K} (h : UnitaryFieldData p f K)

/-- `PSU` in the prime-form model is the stated projective group. -/
noncomputable def suAutPsiEquiv {n : ℕ} (hn : 1 ≤ n) :
    StatedProj (StatedSU n (p ^ f) K) ≃*
      primeFormP h ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
  (unitaryPSUEquiv h hn).symm.trans
  (QuotientGroup.congr (unitaryScalars h n)
    (normOneScalars h (gramSU h (1 : Matrix (Fin n) (Fin n) K)) n)
    (MulEquiv.subgroupCongr (unitarySU_eq_gramSU h n)) (by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨c, hcN, hcn, hw'⟩ := mem_normOneScalars.mp hw
        exact mem_normOneScalars.mpr ⟨c, hcN, hcn, by simpa using hw'⟩
      · intro hz
        obtain ⟨c, hcN, hcn, hz'⟩ := mem_normOneScalars.mp hz
        refine ⟨(MulEquiv.subgroupCongr (unitarySU_eq_gramSU h n)).symm z, ?_, ?_⟩
        · exact mem_normOneScalars.mpr ⟨c, hcN, hcn, by simpa using hz'⟩
        · exact (MulEquiv.subgroupCongr (unitarySU_eq_gramSU h n)).apply_symm_apply z))

/-- Computation rule for `suAutPsiEquiv` on the class of an element `x` of `StatedSU`. -/
theorem suAutPsiEquiv_mk {n : ℕ} (hn : 1 ≤ n) (x : StatedSU n (p ^ f) K) :
    suAutPsiEquiv h hn (projS (StatedSU n (p ^ f) K) x) =
      (QuotientGroup.mk (⟨(x : GL (Fin n) K), by
        have : (x : GL (Fin n) K) ∈ unitarySU p f K n := x.2
        rwa [unitarySU_eq_gramSU h n] at this⟩ :
          gramSU h (1 : Matrix (Fin n) (Fin n) K)) :
        primeFormP h ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
  have h1 : projS (StatedSU n (p ^ f) K) x = unitaryPSUEquiv h hn (unitaryProj h n x) :=
    (unitaryPSUEquiv_unitaryProj h hn x).symm
  rw [h1]
  unfold suAutPsiEquiv
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  exact (QuotientGroup.congr_mk (unitaryScalars h n)
    (normOneScalars h (gramSU h (1 : Matrix (Fin n) (Fin n) K)) n)
    (MulEquiv.subgroupCongr (unitarySU_eq_gramSU h n)) _ x)

/-- Semilinear conjugation `semiConj A φ g` equals `A * glAut φ g * A⁻¹`. -/
theorem suAut_semiConj_eq (A : GL (Fin n) K) (φ : K ≃+* K) (g : GL (Fin n) K) :
    semiConj A φ g = A * glAut φ g * A⁻¹ := by
  ext1
  simp [semiConj, fieldAutGL, coe_glAut]


/-- `glAut φ` and `glAut φ⁻¹` are mutually inverse on `GL (Fin n) K`. -/
theorem suAut_glAut_symm (φ : K ≃+* K) (z : GL (Fin n) K) : glAut φ (glAut φ⁻¹ z) = z := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

/-- Every automorphism of `PSU_n(q)` is semilinear. -/
theorem statedSU_autSemilinear [Fintype K] (hK : Fintype.card K = (p ^ f) ^ 2) (hf : 1 ≤ f)
    (hn : 3 ≤ n) (hq : ¬ (n = 3 ∧ p ^ f = 2)) : AutSemilinear (StatedSU n (p ^ f) K) := by
  classical
  intro α
  set h := suAut_fieldData p f K hK hf with hh
  have hn1 : 1 ≤ n := by omega
  have hC : IsPrimeFormGram (1 : GL (Fin n) K) := isPrimeFormGram_one
  set Φ := suAutPsiEquiv h hn1 with hΦ
  obtain ⟨-, -, -, -, h5, -⟩ := unitary_prime_form_full_semilinear_realization h hC hn hq
  obtain ⟨φ, ⟨A, hA⟩, -⟩ := h5 (Φ.symm.trans (α.trans Φ))
  have hSU : StatedSU n (p ^ f) K = gramSU h (1 : Matrix (Fin n) (Fin n) K) :=
    unitarySU_eq_gramSU h n
  have hAg : ∀ g : GL (Fin n) K, g ∈ StatedSU n (p ^ f) K → A * glAut φ g * (A : GL (Fin n) K)⁻¹
      ∈ StatedSU n (p ^ f) K := by
    intro g hg
    rw [hSU] at hg ⊢
    exact conj_mem_gramSU h _ A.2 (glAut_mem_gramSU h hC φ hg)
  refine ⟨(A : GL (Fin n) K), φ, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom]
      rw [suAut_semiConj_eq]
      exact hAg x hx
    · intro hy
      have hy' := hy
      rw [hSU] at hy'
      have hx : glAut φ⁻¹ ((A : GL (Fin n) K)⁻¹ * y * (A : GL (Fin n) K)⁻¹⁻¹) ∈
          StatedSU n (p ^ f) K := by
        rw [hSU]
        exact glAut_mem_gramSU h hC φ⁻¹ (conj_mem_gramSU h _ (inv_mem A.2) hy')
      refine ⟨_, hx, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom]
      rw [suAut_semiConj_eq, suAut_glAut_symm]
      group
  · intro x y hxy
    apply Φ.injective
    have e1 : Φ (α (projS _ x)) = (Φ.symm.trans (α.trans Φ)) (Φ (projS _ x)) := by simp
    rw [e1, suAutPsiEquiv_mk h hn1 x, hA, suAutPsiEquiv_mk h hn1 y]
    rw [MulAut.mul_apply]
    erw [primeFormFieldAut_mk h hC φ, primeFormConjHom_mk]
    congr 1
    apply Subtype.ext
    rw [hxy, suAut_semiConj_eq]
    rfl

end NikolovSegal.MS.Forms
