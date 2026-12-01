module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SubgroupPeriodizationTrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonholomorphicEisenstein
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticConstantVector

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticEisensteinTrace
open Complex CongruenceSubgroup PoincareSeries NonholomorphicEisenstein QuotientGroup
open HyperbolicQuotient QuadraticConstantVector

/-- The full integral stabilizer of infinity in the ambient modular group. -/
def infinity : Subgroup SL2 where
  carrier := {g | g 1 0=0}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change g 1 0=0 at hg
    change h 1 0=0 at hh
    change (g.val*h.val) 1 0=0
    simp [Matrix.mul_apply,Fin.sum_univ_two,hg,hh]
  inv_mem' := by
    intro g hg
    change g 1 0=0 at hg
    change g⁻¹.val 1 0=0
    simp [Matrix.adjugate_fin_two,hg]

lemma infinity_le (q : ℕ) : infinity≤Gamma0 q := by
  intro g hg
  apply Gamma0_mem.mpr
  rw [show g 1 0=0 from hg,Int.cast_zero]

lemma infinity_subgroupOf (q : ℕ) : infinity.subgroupOf (Gamma0 q)=GammaInfinity q := rfl

/-- Level-one matrices are exactly all ambient integral determinant-one matrices. -/
def levelOne (g : SL2) : Gamma0 1 := ⟨g,Gamma0_mem.mpr (Subsingleton.elim _ _)⟩

/-- The literal old level-one infinity cosets identify with the ambient infinity cosets. -/
def levelOneCoset : LeftCoset 1 ≃ Quotient (rightRel infinity) where
  toFun := Quotient.map (fun g : Gamma0 1 => g.val) (by
    intro a b h
    have hh : b*a⁻¹∈GammaInfinity 1 := rightRel_apply.mp h
    exact rightRel_apply.mpr hh)
  invFun := Quotient.map levelOne (by
    intro a b h
    have hh : b*a⁻¹∈infinity := rightRel_apply.mp h
    exact rightRel_apply.mpr hh)
  left_inv := by
    intro u
    induction u using Quotient.inductionOn with | h g => rfl
  right_inv := by
    intro u
    induction u using Quotient.inductionOn with | h g => rfl

lemma summand_coset {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (s : ℂ) (g : Gamma0 q) (z : UpperHalfPlane) :
    summand χ s (coset g) z=(((g.val • z).im:ℝ):ℂ)^s := by
  simp [summand,term_coset,matrixTerm,nebentypus_one χ hχ,seed,heightPower]

/-- Actual old level-q cosets, with no hidden subgroup-identification cast at consumers. -/
def nested (q : ℕ) : (SL2 ⧸ Gamma0 q) × LeftCoset q ≃ Quotient (rightRel infinity) :=
  SubgroupPeriodizationTrace.nested infinity (Gamma0 q) (infinity_le q)

lemma nested_mk (q : ℕ) (c : SL2 ⧸ Gamma0 q) (g : Gamma0 q) :
    nested q (c,coset g)=Quotient.mk (rightRel infinity) (g.val*c.out⁻¹) :=
  SubgroupPeriodizationTrace.nested_mk infinity (Gamma0 q) (infinity_le q) c g

/-- Genuine level-one summand transported onto the ambient infinity quotient. -/
def ambientTerm (s : ℂ) (z : UpperHalfPlane) (u : Quotient (rightRel infinity)) : ℂ :=
  summand (1 : DirichletCharacter ℂ 1) s (levelOneCoset.symm u) z

lemma ambientTerm_mk (s : ℂ) (z : UpperHalfPlane) (g : SL2) :
    ambientTerm s z (Quotient.mk _ g)=(((g • z).im:ℝ):ℂ)^s :=
  summand_coset _ (by simp) s (levelOne g) z

/-- The original level-q packet is the actual inner periodization of the ambient trace. -/
lemma ambientTerm_nested {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (s : ℂ) (z : UpperHalfPlane) (c : SL2 ⧸ Gamma0 q) (u : LeftCoset q) :
    ambientTerm s z (nested q (c,u))=
      summand χ s u (c.out⁻¹ • z) := by
  induction u using Quotient.inductionOn with | h g =>
    change ambientTerm s z (nested q (c,coset g))=summand χ s (coset g) (c.out⁻¹ • z)
    rw [nested_mk,ambientTerm_mk,summand_coset χ hχ]
    rw [mul_smul]

/-- Exact finite-level trace of the genuine quadratic Eisenstein series on its convergence half-plane. -/
theorem eisenstein_trace {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    {s : ℂ} (hs : 1<s.re) (z : UpperHalfPlane) :
    (∑' c : SL2 ⧸ Gamma0 q, eisenstein χ s (c.out⁻¹ • z))=
      eisenstein (1 : DirichletCharacter ℂ 1) s z := by
  have hm : Summable (ambientTerm s z) :=
    (summable_summand (1 : DirichletCharacter ℂ 1) hs z).comp_injective levelOneCoset.symm.injective
  have he : (∑' u,ambientTerm s z u)=∑' c : SL2 ⧸ Gamma0 q, ∑' u : LeftCoset q,
      ambientTerm s z (nested q (c,u)) :=
    SubgroupPeriodizationTrace.trace_tsum infinity (Gamma0 q) (infinity_le q) _ hm
  simp_rw [ambientTerm_nested χ hχ] at he
  simp_rw [eisenstein_eq_tsum]
  rw [←he]
  exact levelOneCoset.symm.tsum_eq _

end DirichletWeylBound.QuadraticEisensteinTrace
