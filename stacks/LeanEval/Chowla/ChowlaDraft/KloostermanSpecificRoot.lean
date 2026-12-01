import Mathlib
import LeanEval.Chowla.ChowlaDraft.KloostermanFromDirichletRH

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Root-norm bound for the explicit Kloosterman characters

The Kloosterman Dirichlet character has order `p` in characteristic `p`; the general Dirichlet root bound implies the restricted statement `KloostermanDirichletRootNormBound` for these degree-four characters.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open scoped Polynomial BigOperators Classical
noncomputable section

variable {K : Type*} [Field K]

/-- The explicit logarithmic-jet character has characteristic-th root-of-unity values on units. -/
theorem kloostermanDirichletChar_pow_char_apply (p : ℕ) [CharP K p]
    (ψ : AddChar K ℂ) (a b : K)
    {r : AdjoinRoot (kloostermanDirichletModulus K)} (hr : IsUnit r) :
    kloostermanDirichletChar ψ a b r ^ p=1 := by
  rw [kloostermanDirichletChar_apply_unit ψ a b hr,←AddChar.map_nsmul_eq_pow,
    nsmul_eq_mul,CharP.cast_eq_zero,zero_mul,AddChar.map_zero_eq_one]

/-- The pth power is the principal quotient character in characteristic p. -/
theorem kloostermanDirichletChar_pow_char (p : ℕ) [CharP K p]
    (ψ : AddChar K ℂ) (a b : K) :
    kloostermanDirichletChar ψ a b ^ p=1 := by
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply_coe,kloostermanDirichletChar_pow_char_apply p ψ a b u.isUnit,
    MulChar.one_apply_coe]

/-- In prime characteristic the nonprincipal logarithmic-jet character has exact order p. -/
theorem kloostermanDirichletChar_orderOf (p : ℕ) [Fact p.Prime] [CharP K p]
    (ψ : AddChar K ℂ) (hψ : ψ≠0) (a b : K) (ha : a≠0) :
    orderOf (kloostermanDirichletChar ψ a b)=p :=
  orderOf_eq_prime (kloostermanDirichletChar_pow_char p ψ a b)
    (kloostermanDirichletChar_ne_one ψ hψ a b ha)

variable (K)

/-- The sole root bound needed for local Kloosterman sums concerns these explicit degree-four
characters. This definition imposes no condition on other Dirichlet characters. -/
def KloostermanDirichletRootNormBound : Prop :=
  ∀ ψ : AddChar K ℂ, ψ≠0 → ∀ a b : K, a≠0 →
    ∀ z ∈ (polynomialDirichletPolynomial (kloostermanDirichletModulus K)
      (kloostermanDirichletChar ψ a b)).roots, ‖z⁻¹‖≤ Real.sqrt (Nat.card K : ℝ)

variable {K}

/-- The full Dirichlet root bound implies the restricted degree-four character hypothesis. -/
theorem kloostermanDirichletRootNormBound_of_rootNormBound
    (hroot : PolynomialDirichletRootNormBound K) : KloostermanDirichletRootNormBound K := by
  intro ψ hψ a b ha z hz
  simpa only [Real.sqrt_eq_rpow] using
    hroot _ (kloostermanDirichletModulus_monic K) _
      (kloostermanDirichletChar_ne_one ψ hψ a b ha) z hz

/-- Root bounds for the explicit degree-four characters imply the local Kloosterman Weil bound. -/
theorem finiteFieldKloostermanWeil_of_specificRootNormBound [Fintype K]
    (hroot : KloostermanDirichletRootNormBound K) : FiniteFieldKloostermanWeilBound K := by
  intro ψ hψ a b _ha hb
  rw [norm_completeKloostermanSum_eq_dirichlet_coefficient ψ b a]
  apply norm_one_add_linear_sum_le_two_sqrt_of_degree_four
    (kloostermanDirichletModulus_monic K) (kloostermanDirichletModulus_natDegree K)
    (kloostermanDirichletChar_ne_one ψ hψ b a hb) (kloostermanDirichletChar_even ψ b a)
  intro z hz
  simpa only [Real.sqrt_eq_rpow] using hroot ψ hψ b a hb z hz

variable (F : Type*) [Field F] [Finite F]

/-- Only the explicit Kloosterman character family is needed over each polynomial residue field. -/
def PolynomialResidueKloostermanRootNormBound : Prop :=
  ∀ P : F[X], P.Monic → ∀ hP : Irreducible P,
    letI : Fact (Irreducible P) := ⟨hP⟩
    letI : Finite (AdjoinRoot P) := finite_quotient_span_polynomial hP.ne_zero
    KloostermanDirichletRootNormBound (AdjoinRoot P)

variable {F}

/-- The old full residue root hypothesis supplies the restricted Kloosterman family. -/
theorem polynomialResidueKloostermanRootNormBound_of_rootNormBound
    (hroot : PolynomialResidueDirichletRootNormBound F) :
    PolynomialResidueKloostermanRootNormBound F := by
  intro P hP hiP
  let : Fact (Irreducible P) := ⟨hiP⟩
  let : Finite (AdjoinRoot P) := finite_quotient_span_polynomial hiP.ne_zero
  exact kloostermanDirichletRootNormBound_of_rootNormBound (hroot P hP hiP)

/-- Restricted residue-field roots provide the complete polynomial local Weil input. -/
theorem polynomialKloostermanWeil_of_residue_specificRootNormBound
    (hroot : PolynomialResidueKloostermanRootNormBound F) : PolynomialKloostermanWeil F := by
  intro P hP hiP
  let : Fact (Irreducible P) := ⟨hiP⟩
  let : Finite (AdjoinRoot P) := finite_quotient_span_polynomial hiP.ne_zero
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  exact finiteFieldKloostermanWeil_of_specificRootNormBound (hroot P hP hiP)

end
end ChowlaAndTwinPrimeOverFqT
