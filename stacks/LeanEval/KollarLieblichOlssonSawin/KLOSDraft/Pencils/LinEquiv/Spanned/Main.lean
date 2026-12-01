module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.NonComposite
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Member

set_option maxSynthPendingDepth 3

/-!
# Book 6.5.7 (b), core: `S₁ ~ S₂` spans a linear pencil (cluster P-lin)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Plin

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem exists_linearPencil_of_linEquiv' (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ S₁ S₂ : Set (CodimOne X), S₁.Finite → S₂.Finite → Disjoint S₁ S₂ →
      LinEquiv X (Div.ofSet S₁) (Div.ofSet S₂) →
      (∃ y ∈ S₁, IsGeomIntegralDiv f y) → (∃ y ∈ S₂, IsGeomIntegralDiv f y) →
      IsConnected (tSupp S₁ \ (tSupp S₁ ∩ tSupp S₂)) →
      IsConnected (tSupp S₂ \ (tSupp S₁ ∩ tSupp S₂)) →
      ∃ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 ∧ IsNonComposite F ∧
        IsLinearPencil F ∧ S₁ ∈ algTPencil F ∧ S₂ ∈ algTPencil F ∧
        IsTrueMember F S₁ ∧ IsTrueMember F S₂ := by
  letI := functionFieldAlgebra f
  intro S₁ S₂ h₁ h₂ hdis hlin hg₁ hg₂ hc₁ hc₂
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  obtain ⟨h, hh0, hhord⟩ := hlin
  obtain ⟨y₁, hy₁S, hy₁g⟩ := hg₁
  obtain ⟨y₂, hy₂S, -⟩ := hg₂
  have hy₁₂ : y₁ ∉ S₂ := fun h' => Set.disjoint_left.mp hdis hy₁S h'
  have hy₂₁ : y₂ ∉ S₁ := fun h' => Set.disjoint_left.mp hdis h' hy₂S
  have hord : ∀ y : CodimOne X, X.ord h y.1 = Div.ofSet S₁ y - Div.ofSet S₂ y := hhord
  have hcalc : ∀ y : CodimOne X, (y ∈ S₁ → X.ord h y.1 = 1) ∧ (y ∈ S₂ → X.ord h y.1 = -1) ∧
      (y ∉ S₁ → y ∉ S₂ → X.ord h y.1 = 0) := by
    intro y
    have e := hord y
    simp only [Div.ofSet] at e
    refine ⟨fun hy => ?_, fun hy => ?_, fun hy hy' => ?_⟩
    · have : y ∉ S₂ := fun h' => Set.disjoint_left.mp hdis hy h'
      simp [hy, this] at e; exact e
    · have : y ∉ S₁ := fun h' => Set.disjoint_left.mp hdis h' hy
      simp [hy, this] at e; exact e
    · simp [hy, hy'] at e; exact e
  have htr : Transcendental k h := by
    intro halg
    obtain ⟨c, hc⟩ := hX.algClosed h halg
    have hc0 : c ≠ 0 := by
      rintro rfl; apply hh0; rw [← hc]; simp
    have := constOrd_functionFieldAlgebra f c hc0 y₁.1
    rw [hc] at this
    have := (hcalc y₁).1 hy₁S
    omega
  have hh0' : h ≠ 0 := hh0
  have hS₁ : ∀ y : CodimOne X, y ∈ S₁ ↔ 0 < X.ord h y.1 := by
    intro y
    constructor
    · intro hy; rw [(hcalc y).1 hy]; omega
    · intro hy
      by_contra hy1
      by_cases hy2 : y ∈ S₂
      · have := (hcalc y).2.1 hy2; omega
      · have := (hcalc y).2.2 hy1 hy2; omega
  have hT₁ : ∀ y : CodimOne X, y ∈ S₂ ↔ X.ord h y.1 < 0 := by
    intro y
    constructor
    · intro hy; rw [(hcalc y).2.1 hy]; omega
    · intro hy
      by_contra hy2
      by_cases hy1 : y ∈ S₁
      · have := (hcalc y).1 hy1; omega
      · have := (hcalc y).2.2 hy1 hy2; omega
  have hS₂ : ∀ y : CodimOne X, y ∈ S₂ ↔ 0 < X.ord h⁻¹ y.1 := by
    intro y; rw [ord_inv hh0', hT₁ y]; omega
  have hT₂ : ∀ y : CodimOne X, y ∈ S₁ ↔ X.ord h⁻¹ y.1 < 0 := by
    intro y; rw [ord_inv hh0', hS₁ y]; omega
  have hm₁ := member_of_div hX h htr S₁ S₂ ⟨y₁, hy₁S⟩ ⟨y₂, hy₂S⟩ hS₁
    (fun y hy => (hcalc y).1 hy) hT₁ hc₁
  have hm₂ := member_of_div hX h⁻¹ (transcendental_inv htr) S₂ S₁ ⟨y₂, hy₂S⟩ ⟨y₁, hy₁S⟩ hS₂
    (fun y hy => by rw [ord_inv hh0', (hcalc y).2.1 hy]; norm_num) hT₂
    (by rwa [Set.inter_comm])
  rw [adjoin_inv_eq htr] at hm₂
  refine ⟨IntermediateField.adjoin k {h}, trdeg_adjoin_simple htr,
    isNonComposite_adjoin hX h htr S₁ S₂ h₁ h₂ ⟨y₂, hy₂S⟩ hS₁ hT₁
      (fun y hy => (hcalc y).1 hy) ⟨y₁, hy₁S, hy₁g⟩ hc₁,
    ⟨h, htr, rfl⟩, hm₁.1, hm₂.1, hm₁.2, hm₂.2⟩

end KLOS.Plin

end
