module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPhysicalLine
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFullPhysicalJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.CarrierGaussianAllOrder

/-- One constant controls every required actual v-jet, with arbitrary spectral decay and all
logarithmic AFE scales free. The finite constants are aggregated after the order is fixed. -/
theorem exists_jet_bound (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A)
    (M N j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b X Y₁ Y₂ v : ℝ) (a : Fin 3 → ℝ),
    σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 1≤X → v∈Icc v₀ v₁ → a∈A →
    ∀ k≤N, ‖iteratedDeriv k (AdmissibleShortGaussianPhysical.physical χ j l m σ s T Δ b Y₁ Y₂ X a) v‖≤
      C*Δ^k*X^(-3/2:ℝ)/(1+Δ*|v|)^M := by
  choose C hC hb using fun k : Fin (N+1) =>
    AdmissibleShortFullPhysicalJets.exists_point_bound v₀ v₁ hA M k j l m
  let D : ℝ := 1+∑ k : Fin (N+1), C k
  have hD : 0<D := by dsimp [D];have := Finset.sum_nonneg (fun k (_ : k∈Finset.univ) => (hC k).le);linarith
  refine ⟨D,hD,?_⟩
  intro q χ σ s T Δ b X Y₁ Y₂ v a hσ hs hΔ hDT hbt hX hv ha k hk
  let kn : Fin (N+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  have hc : C kn≤D := by
    have h := Finset.single_le_sum (fun i (_ : i∈Finset.univ) => (hC i).le) (Finset.mem_univ kn)
    dsimp [D]
    linarith
  have h := hb kn χ σ s T Δ b X Y₁ Y₂ v a hσ hs hΔ hDT hbt hX hv ha
  have hl := CarrierPhysicalLine.norm_physical_deriv_le χ j l m k σ hs hΔ
    (by nlinarith : Δ≤T) hbt.le (by linarith : 0<X) Y₁ Y₂ v a
  apply (hl.trans h).trans
  gcongr

end DirichletWeylBound.CarrierGaussianAllOrder
