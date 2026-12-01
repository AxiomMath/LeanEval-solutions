module
public import Mathlib.Analysis.InnerProductSpace.LinearMap

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.NormalizedConstantProjection
open Complex InnerProductSpace
open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The continuous rank-one projection with the literal volume normalization. -/
def projection (e : H) (V : ℝ) : H →L[ℂ] H := (V:ℂ)⁻¹ • rankOne ℂ e e

lemma projection_apply (e F : H) (V : ℝ) :
    projection e V F=(inner ℂ e F/(V:ℂ)) • e := by
  simp only [projection,smul_apply,rankOne_apply,smul_smul]
  congr 1
  ring

lemma projection_self (e : H) {V : ℝ} (hV : 0<V) (he : inner ℂ e e=(V:ℂ)) :
    projection e V e=e := by
  rw [projection_apply,he,div_self (ofReal_ne_zero.mpr hV.ne'),one_smul]

lemma idempotent (e : H) {V : ℝ} (hV : 0<V) (he : inner ℂ e e=(V:ℂ)) (F : H) :
    projection e V (projection e V F)=projection e V F := by
  rw [projection_apply e F,map_smul,projection_self e hV he]

lemma orthogonal (e : H) {V : ℝ} (hV : 0<V) (he : inner ℂ e e=(V:ℂ)) (F : H) :
    inner ℂ e (F-projection e V F)=0 := by
  rw [inner_sub_right,projection_apply,inner_smul_right,he,div_mul_cancel₀ _ (ofReal_ne_zero.mpr hV.ne'),sub_self]

lemma gram (e : H) {V : ℝ} (hV : 0<V) (he : inner ℂ e e=(V:ℂ)) (F G : H) :
    inner ℂ (G-projection e V G) (F-projection e V F)=
      inner ℂ G F-(inner ℂ e F*conj (inner ℂ e G))/(V:ℂ) := by
  simp only [projection_apply,inner_sub_left,inner_sub_right,inner_smul_left,
    inner_smul_right,he,map_div₀,conj_ofReal]
  rw [←inner_conj_symm e G,conj_conj]
  field_simp [ofReal_ne_zero.mpr hV.ne']
  ring

lemma range_eq (e : H) {V : ℝ} (hV : 0<V) (he : inner ℂ e e=(V:ℂ)) :
    (projection e V).range=Submodule.span ℂ {e} := by
  apply le_antisymm
  · rintro _ ⟨F,rfl⟩
    change projection e V F ∈ Submodule.span ℂ {e}
    rw [projection_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · apply Submodule.span_le.mpr
    intro F hF
    have hFe : F=e := Set.mem_singleton_iff.mp hF
    subst F
    exact ⟨e,projection_self e hV he⟩

end DirichletWeylBound.NormalizedConstantProjection
