module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineThetaZeroVector
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineEvenIndexed
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCuspBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffineEvenMassEnvelope
open Matrix UpperHalfPlane Complex Set TernaryThetaLattice
open TernaryThetaAffineEvenIndexed
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]

lemma indexed_zero (χ : DirichletCharacter ℂ q) (z τ : ℍ) : indexedTerm χ z τ 0=0 := by
  rw [indexed_formula]
  have hz : (parameter (q*q) (0 : Fin 3→ℤ)).val=0 := by
    ext i
    fin_cases i <;> simp [parameter]
  have hf : TernaryThetaAffineFinite.indexed χ 0=0 := by
    rw [TernaryThetaAffineFinite.indexed,AffineThetaFinite.indexed_eq,hz,
      if_neg (AffineThetaZeroVector.not_selected_zero (q*q))]
  rw [hf,zero_mul]

lemma norm_indexed_le (χ : DirichletCharacter ℂ q) (z τ : ℍ) (w : Fin 3→ℤ) :
    ‖indexedTerm χ z τ w‖≤‖TernaryThetaCosetKernel.term (q*q) 0 z τ w‖ := by
  rw [indexed_formula,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (TernaryThetaAffineFinite.indexed_norm χ w)

lemma uniform_bound (χ : DirichletCharacter ℂ q) {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    ∃b : (Fin 3→ℤ)→ℝ,Summable b ∧ ∀z∈K,∀τ : ℍ,δ≤τ.im → ∀w,‖indexedTerm χ z τ w‖≤b w := by
  obtain ⟨b,hb,h⟩ := TernaryThetaCosetKernel.uniform_bound (q*q) 0 hK hδ
  exact ⟨b,hb,fun z hz τ hτ w=>(norm_indexed_le χ z τ w).trans (h z hz τ hτ w)⟩

lemma cusp_summand_bound (χ : DirichletCharacter ℂ q) (σ : SL(2,ℤ)) {δ : ℝ} (hδ : 0<δ) :
    ∃C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im → ∀w : Fin 3→ℤ,
      ‖indexedTerm χ (σ • z) τ w‖≤C*z.im^6*TernaryThetaGaussianScale.tripleWeight w := by
  obtain ⟨C,hC,h⟩ := TernaryThetaCuspBound.summand_bound (q*q) 0 σ hδ
  exact ⟨C,hC,fun z hx hy τ hτ w=>(norm_indexed_le χ (σ • z) τ w).trans (h z hx hy τ hτ w)⟩

end DirichletWeylBound.AffineEvenMassEnvelope
