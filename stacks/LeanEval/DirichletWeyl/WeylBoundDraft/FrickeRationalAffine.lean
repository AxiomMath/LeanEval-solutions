module
public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FrickeRationalAffine
open Matrix Matrix.SpecialLinearGroup UpperHalfPlane OnePoint
open scoped MatrixGroups

/-- The real action of an actual rational GL matrix. -/
def real (g : GL (Fin 2) ℚ) : GL (Fin 2) ℝ := g.map (Rat.castHom ℝ)

lemma real_entry (g : GL (Fin 2) ℚ) (i j : Fin 2) : real g i j=(g i j:ℝ) := rfl

lemma real_SL (δ : SL(2,ℤ)) : real (mapGL ℚ δ)=mapGL ℝ δ := by
  apply GeneralLinearGroup.ext
  intro i j
  change ((δ i j:ℚ):ℝ)=(δ i j:ℝ)
  norm_cast

lemma real_det (g : GL (Fin 2) ℚ) : (real g).val.det=(g.val.det:ℝ) :=
  ((Rat.castHom ℝ).map_det g.val).symm

lemma real_pos (g : GL (Fin 2) ℚ) (hg : 0<g.val.det) : 0<(real g).val.det := by
  rw [real_det]
  exact_mod_cast hg

/-- The rational triangle fixing infinity acts by its actual positive rational slope. -/
lemma affine (g : GL (Fin 2) ℚ) (hg : 0<g.val.det) (hc : g 1 0=0) :
    0<g 0 0/g 1 1 ∧ ∀ z : ℍ,
      ((real g • z:ℍ):ℂ)=(g 0 0/g 1 1:ℚ)*(z:ℂ)+(g 0 1/g 1 1:ℚ) := by
  have had : 0<g 0 0*g 1 1 := by simpa only [Matrix.det_fin_two,hc,mul_zero,sub_zero] using hg
  have hd : g 1 1≠0 := by intro h; simp [h] at had
  refine ⟨div_pos_iff.mpr (mul_pos_iff.mp had),fun z => ?_⟩
  rw [coe_smul_of_det_pos (real_pos g hg)]
  simp only [num,denom,real_entry,hc,Rat.cast_zero,Complex.ofReal_zero,zero_mul,zero_add]
  have hdC : (g 1 1:ℂ)≠0 := by exact_mod_cast hd
  push_cast
  field_simp

/-- Every rational positive-determinant matrix has an integral image cusp and a rational triangle. -/
lemma exists_triangle (g : GL (Fin 2) ℚ) (hg : 0<g.val.det) (σ : SL(2,ℤ)) :
    ∃ δ : SL(2,ℤ), ∃ M : GL (Fin 2) ℚ,
      M 1 0=0 ∧ 0<M.val.det ∧ g*mapGL ℚ σ=mapGL ℚ δ*M := by
  obtain ⟨δ,hδ⟩ := OnePoint.exists_mem_SL2 ℤ ((g*mapGL ℚ σ) • (∞ : OnePoint ℚ))
  let M : GL (Fin 2) ℚ := (mapGL ℚ δ)⁻¹*(g*mapGL ℚ σ)
  have hm : M • (∞ : OnePoint ℚ)=∞ := by
    dsimp only [M]
    rw [mul_smul,←hδ,inv_smul_smul]
  refine ⟨δ,M,OnePoint.smul_infty_eq_self_iff.mp hm,?_,?_⟩
  · change 0<(M.det:ℚ)
    have hg' : 0<(g.det:ℚ) := hg
    simpa only [M,map_mul,map_inv,det_mapGL,inv_one,one_mul,mul_one] using hg'
  · dsimp only [M]
    group

lemma positive_nat_ratio (a : ℚ) (ha : 0<a) :
    ∃ A B : ℕ, 0<A ∧ 0<B ∧ (a:ℝ)=(A:ℝ)/B := by
  have hn : 0<a.num := Rat.num_pos.mpr ha
  refine ⟨a.num.natAbs,a.den,Int.natAbs_pos.mpr hn.ne',a.den_pos,?_⟩
  rw [Rat.cast_def,Nat.cast_natAbs,abs_of_pos hn]

end DirichletWeylBound.FrickeRationalAffine
