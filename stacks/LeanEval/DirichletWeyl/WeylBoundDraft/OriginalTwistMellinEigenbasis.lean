module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistMellinData
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalParityHeckeEigenbasis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalTwistMellinEigenbasis
open EffectiveNebentypus AutomorphicLaplacian CuspidalZeroModeClosed
variable {q : ℕ} [NeZero q]

/-- An actual original cusp Hilbert basis with original A, normalized prime-Hecke and reflection
equations carries the proved genuine finite-twist Dirichlet-series/Mellin identification.
All analytic inputs are produced; zero first coefficient remains an explicit geometric zero branch. -/
theorem exists_basis (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (closedSubmodule χ)) (lam parity : ι → ℝ) (μ : ℕ → ι → ℝ),
      (∀ i, 0≤lam i ∧ ∃ (hd : (e i).val ∈ Domain (character χ) (norm_character χ))
        (he : laplacian (character χ) (norm_character χ) ⟨(e i).val,hd⟩=(lam i:ℂ) • (e i).val),
        OriginalTwistMellinData.Data χ ⟨(e i).val,hd⟩ (lam i) he (parity i:ℂ)) ∧
      (∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
        let : Fact p.Prime := ⟨hp⟩
        ∀ i, χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ (e i).val=(μ p i:ℂ) • (e i).val) ∧
      (∀ i, parity i=1 ∨ parity i= -1) ∧
      (∀ i, OriginalReflection.operator χ (e i).val=(parity i:ℂ) • (e i).val) ∧
      ∀ L : ℝ, 0≤L → Finite {i : ι // lam i=L} := by
  classical
  obtain ⟨ι,e,lam,μ₀,parity,hL,hB,hsign,hR,hfinite⟩ := OriginalParityHeckeEigenbasis.exists_basis χ
  let μ : ℕ → ι → ℝ := fun p i => if h : p.Prime ∧ p.Coprime q then μ₀ ⟨p,h⟩ i else 0
  have hT : ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
      let : Fact p.Prime := ⟨hp⟩
      ∀ i, χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ (e i).val=(μ p i:ℂ) • (e i).val := by
    intro p hp hpq
    dsimp only
    intro i
    simpa only [μ,dite_eq_left (And.intro hp hpq)] using hB ⟨p,⟨hp,hpq⟩⟩ i
  refine ⟨ι,e,lam,parity,μ,?_,hT,hsign,hR,hfinite⟩
  intro i
  obtain ⟨hi,hd,he⟩ := hL i
  have hsq : (parity i:ℂ)^2=1 := by
    rcases hsign i with h|h <;> simp only [h] <;> norm_num
  exact ⟨hi,hd,he,OriginalTwistMellinData.data χ hχ ⟨(e i).val,hd⟩ (lam i) he
    (e i).property hi (fun p => μ p i) (fun p hp hpq => hT p hp hpq i) (parity i:ℂ) hsq (hR i)⟩

end DirichletWeylBound.OriginalTwistMellinEigenbasis
