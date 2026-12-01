module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalReflectionParity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalEvenHilbert
open Complex MeasureTheory CompactQuotientL2 OriginalReflectionParity
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- The actual even projection is a bounded complex-linear operator. -/
def projection : DomainL2 q →L[ℂ] DomainL2 q :=
  (1/2:ℂ) • (ContinuousLinearMap.id ℂ _ + OriginalReflection.operator χ)

lemma projection_apply (F : DomainL2 q) : projection χ F = evenPart χ F := rfl

lemma norm_reflection (F : DomainL2 q) : ‖OriginalReflection.operator χ F‖ = ‖F‖ :=
  OriginalReflection.norm_value χ F

lemma inner_reflection (F G : DomainL2 q) :
    inner ℂ (OriginalReflection.operator χ F) G = inner ℂ F (OriginalReflection.operator χ G) :=
  OriginalReflection.symmetric χ F G

lemma inner_even_left (F G : DomainL2 q) :
    inner ℂ (evenPart χ F) G = inner ℂ F (evenPart χ G) := by
  simp only [evenPart, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right]
  rw [inner_reflection χ F G]
  simp only [map_div₀, map_one, map_ofNat]

lemma inner_even_odd (F G : DomainL2 q) :
    inner ℂ (evenPart χ F) (oddPart χ G) = 0 := by
  have h := inner_reflection χ (evenPart χ F) (oddPart χ G)
  rw [even_reflection, odd_reflection, inner_neg_right] at h
  linear_combination (1/2:ℂ) * h

lemma norm_even_sq (F : DomainL2 q) :
    ‖evenPart χ F‖^2 = (‖F‖^2 + (inner ℂ F (OriginalReflection.operator χ F)).re)/2 := by
  rw [evenPart, norm_smul, mul_pow, norm_add_sq (𝕜 := ℂ), norm_reflection]
  norm_num
  ring

lemma norm_odd_sq (F : DomainL2 q) :
    ‖oddPart χ F‖^2 = (‖F‖^2 - (inner ℂ F (OriginalReflection.operator χ F)).re)/2 := by
  rw [oddPart, norm_smul, mul_pow, norm_sub_sq (𝕜 := ℂ), norm_reflection]
  norm_num
  ring

lemma norm_parts (F : DomainL2 q) : ‖evenPart χ F‖^2 + ‖oddPart χ F‖^2 = ‖F‖^2 := by
  rw [norm_even_sq, norm_odd_sq]
  ring

lemma norm_even_sq_le (F : DomainL2 q) : ‖evenPart χ F‖^2 ≤ ‖F‖^2 := by
  have h := norm_parts χ F
  nlinarith [sq_nonneg ‖oddPart χ F‖]

lemma norm_even_le (F : DomainL2 q) : ‖evenPart χ F‖ ≤ ‖F‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_even_sq_le χ F)

lemma norm_projection_le : ‖projection χ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro F
  simpa only [one_mul, projection_apply] using norm_even_le χ F

lemma evenPart_eq (F : DomainL2 q) (hF : OriginalReflection.operator χ F = F) : evenPart χ F = F := by
  rw [evenPart, hF]
  module

lemma idempotent (F : DomainL2 q) : evenPart χ (evenPart χ F) = evenPart χ F :=
  evenPart_eq χ _ (even_reflection χ F)

lemma inner_even_of_even (F G : DomainL2 q) (hF : OriginalReflection.operator χ F = F) :
    inner ℂ F (evenPart χ G) = inner ℂ F G := by
  rw [← inner_even_left, evenPart_eq χ F hF]

lemma inner_even_of_odd (F G : DomainL2 q) (hF : OriginalReflection.operator χ F = -F) :
    inner ℂ F (evenPart χ G) = 0 := by
  have h := inner_reflection χ F (evenPart χ G)
  rw [hF, even_reflection, inner_neg_left] at h
  linear_combination (-1/2:ℂ) * h

/-- Bounded even projection commutes with every genuine strong Hilbert limit. -/
lemma tendsto_even {α : Type*} {l : Filter α} {u : α → DomainL2 q} {F : DomainL2 q}
    (h : Filter.Tendsto u l (nhds F)) :
    Filter.Tendsto (fun a => evenPart χ (u a)) l (nhds (evenPart χ F)) :=
  (projection χ).continuous.tendsto F |>.comp h

end DirichletWeylBound.OriginalEvenHilbert
