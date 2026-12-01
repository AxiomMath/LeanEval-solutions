module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.HilbDefs

set_option maxSynthPendingDepth 3

/-!
# Coefficientwise functionals on polynomial rings (helper for base change)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Filter Polynomial

universe u

namespace KLOS.Chow.N1.Calc.Emb

variable {m : ℕ} {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

/-- Apply a `k`-linear functional `l : Ω → k` to the coefficients of a polynomial over `Ω`. -/
def lamFun (l : Ω →ₗ[k] k) (p : MvPolynomial (Fin (m + 1)) Ω) : MvPolynomial (Fin (m + 1)) k :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (l (p.coeff d))

theorem coeff_lamFun (l : Ω →ₗ[k] k) (p : MvPolynomial (Fin (m + 1)) Ω) (d : Fin (m + 1) →₀ ℕ) :
    (lamFun l p).coeff d = l (p.coeff d) := by
  classical
  unfold lamFun
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single d]
  · by_cases h : d ∈ p.support
    · simp
    · simp [MvPolynomial.notMem_support_iff.mp h]
  · intro b _ hb; simp [hb]
  · intro h; simp [MvPolynomial.notMem_support_iff.mp h]

/-- `lamFun` as an additive map. -/
def lam (l : Ω →ₗ[k] k) : MvPolynomial (Fin (m + 1)) Ω →+ MvPolynomial (Fin (m + 1)) k :=
  AddMonoidHom.mk' (lamFun l) (by
    intro p q
    ext d
    simp [coeff_lamFun])

theorem coeff_lam (l : Ω →ₗ[k] k) (p : MvPolynomial (Fin (m + 1)) Ω) (d : Fin (m + 1) →₀ ℕ) :
    (lam l p).coeff d = l (p.coeff d) := coeff_lamFun l p d

theorem lam_map_smul (l : Ω →ₗ[k] k) (ω : Ω) (f : MvPolynomial (Fin (m + 1)) k) :
    lam l (ω • MvPolynomial.map (algebraMap k Ω) f) = l ω • f := by
  ext d
  rw [coeff_lam, MvPolynomial.coeff_smul, MvPolynomial.coeff_map, MvPolynomial.coeff_smul,
    smul_eq_mul, smul_eq_mul, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem lam_C_mul (l : Ω →ₗ[k] k) (ω : Ω) (x : MvPolynomial (Fin (m + 1)) Ω) :
    lam l (MvPolynomial.C ω * x) = lam (l ∘ₗ LinearMap.mulLeft k ω) x := by
  ext d
  simp [coeff_lam, MvPolynomial.coeff_C_mul]

theorem lam_X_mul (l : Ω →ₗ[k] k) (i : Fin (m + 1)) (x : MvPolynomial (Fin (m + 1)) Ω) :
    lam l (MvPolynomial.X i * x) = MvPolynomial.X i * lam l x := by
  ext d
  simp only [coeff_lam, MvPolynomial.coeff_X_mul']
  split_ifs <;> simp [coeff_lam]

theorem lam_mul_mem (I : Ideal (MvPolynomial (Fin (m + 1)) k))
    (x : MvPolynomial (Fin (m + 1)) Ω) (hx : ∀ l : Ω →ₗ[k] k, lam l x ∈ I)
    (c : MvPolynomial (Fin (m + 1)) Ω) : ∀ l : Ω →ₗ[k] k, lam l (c * x) ∈ I := by
  induction c using MvPolynomial.induction_on with
  | C ω => intro l; rw [lam_C_mul]; exact hx _
  | add p q hp hq => intro l; rw [add_mul, map_add]; exact I.add_mem (hp l) (hq l)
  | mul_X p i hp =>
    intro l
    rw [mul_comm p, mul_assoc, lam_X_mul]
    exact I.mul_mem_left _ (hp l)

theorem lam_mem (I : Ideal (MvPolynomial (Fin (m + 1)) k))
    {x : MvPolynomial (Fin (m + 1)) Ω}
    (hx : x ∈ Ideal.map (MvPolynomial.map (algebraMap k Ω)) I) (l : Ω →ₗ[k] k) :
    lam l x ∈ I := by
  revert l
  rw [Ideal.map] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, hf, rfl⟩ := hy
    intro l
    have := lam_map_smul l 1 f
    rw [one_smul] at this
    rw [this]
    rw [MvPolynomial.smul_eq_C_mul]
    exact I.mul_mem_left _ hf
  | zero => intro l; simp
  | add a b _ _ ha hb => intro l; rw [map_add]; exact I.add_mem (ha l) (hb l)
  | smul c a _ ha =>
    intro l
    exact lam_mul_mem I a ha c l

end KLOS.Chow.N1.Calc.Emb

end
