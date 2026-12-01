module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryTraceZero
public import Mathlib.Tactic.LinearCombination

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.IntegralSplitConjugacy
open Matrix TernaryTraceZero
open scoped MatrixGroups

/-- A nonzero integral eigenvector can be divided by its actual gcd. -/
lemma primitive_of_eigenvector (v : Fin 3→ℤ) {u w : ℤ} (hn : u≠0 ∨ w≠0)
    (h₁ : v 0*u+v 1*w=u) (h₂ : v 2*u-v 0*w=w) :
    ∃a b : ℤ,IsCoprime a b ∧ v 0*a+v 1*b=a ∧ v 2*a-v 0*b=b := by
  have hp : 0<Int.gcd u w := hn.elim (Int.gcd_pos_of_ne_zero_left w) (Int.gcd_pos_of_ne_zero_right u)
  obtain ⟨a,b,hab,hu,hw⟩ := Int.exists_gcd_one hp
  have hd : (Int.gcd u w:ℤ)≠0 := by exact_mod_cast hp.ne'
  refine ⟨a,b,Int.isCoprime_iff_gcd_eq_one.mpr hab,?_,?_⟩
  · apply mul_right_cancel₀ hd
    linear_combination h₁-v 0*hu-v 1*hw+hu
  · apply mul_right_cancel₀ hd
    linear_combination h₂-v 2*hu+v 0*hw+hw

/-- An integral norm-one trace-zero matrix has a primitive integral +1 eigenvector. -/
lemma primitive_eigenvector (v : Fin 3→ℤ) (hv : quadratic v=1) :
    ∃a b : ℤ,IsCoprime a b ∧ v 0*a+v 1*b=a ∧ v 2*a-v 0*b=b := by
  change v 0^2+v 1*v 2=1 at hv
  by_cases hx : v 0+1=0
  · by_cases hz : v 2=0
    · have hx0 : v 0= -1 := by omega
      apply primitive_of_eigenvector v (u:=v 1) (w:=2) (Or.inr (by norm_num))
      · rw [hx0];ring
      · rw [hx0,hz];norm_num
    · apply primitive_of_eigenvector v (u:=v 0+1) (w:=v 2) (Or.inr hz) <;> nlinarith
  · apply primitive_of_eigenvector v (u:=v 0+1) (w:=v 2) (Or.inl hx) <;> nlinarith

/-- Every integral norm-one trace-zero matrix is integrally conjugate to an upper triangular one. -/
lemma triangular (v : Fin 3→ℤ) (hv : quadratic v=1) :
    ∃g : SL(2,ℤ),∃k : ℤ,conjugate g ![1,k,0]=v := by
  obtain ⟨a,c,hac,h₁,h₂⟩ := primitive_eigenvector v hv
  obtain ⟨g,ha,hc⟩ := hac.exists_SL2_col 0
  have hd : g 0 0*g 1 1-g 0 1*g 1 0=1 := by simpa only [Matrix.det_fin_two] using g.property
  rw [←ha,←hc] at h₁ h₂
  have hw₀ : conjugate g⁻¹ v 0=1 := by
    simp [conjugate,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
    linear_combination g 1 1*h₁-g 0 1*h₂+hd
  have hw₂ : conjugate g⁻¹ v 2=0 := by
    simp [conjugate,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
    linear_combination g 0 0*h₂-g 1 0*h₁
  have he : conjugate g⁻¹ v=![1,conjugate g⁻¹ v 1,0] := by
    ext i
    fin_cases i <;> simp [hw₀,hw₂]
  refine ⟨g,conjugate g⁻¹ v 1,?_⟩
  rw [←he,←conjugate_mul,mul_inv_cancel,conjugate_one]

/-- The two integral split classes must both be retained; reduction is modulo two. -/
lemma two_classes (v : Fin 3→ℤ) (hv : quadratic v=1) :
    ∃g : SL(2,ℤ),∃e : ℤ,(e=0 ∨ e=1) ∧ conjugate g ![1,e,0]=v := by
  obtain ⟨g,k,hk⟩ := triangular v hv
  let u : SL(2,ℤ) := ⟨!![1,-(k/2);0,1],by norm_num [Matrix.det_fin_two_of]⟩
  have he : k%2=0 ∨ k%2=1 := by omega
  refine ⟨g*u,k%2,he,?_⟩
  rw [conjugate_mul]
  have hu : conjugate u ![1,k%2,0]=![1,k,0] := by
    ext i
    fin_cases i <;> simp [conjugate,u]
    omega
  rw [hu,hk]

/-- The off-diagonal-one class is not integrally conjugate to the diagonal class. -/
lemma classes_distinct (g : SL(2,ℤ)) : conjugate g ![1,0,0]≠![1,1,0] := by
  intro hg
  have h := congrFun hg 1
  simp [conjugate] at h
  have hd : (2:ℤ)∣1 := ⟨-(g 0 0*g 0 1),by linear_combination -h⟩
  norm_num at hd

end DirichletWeylBound.IntegralSplitConjugacy
