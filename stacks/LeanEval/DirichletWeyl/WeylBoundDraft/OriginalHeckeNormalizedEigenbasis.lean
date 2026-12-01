module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHeckeEigenbasis
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHeckeMultiplicativity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalHeckeNormalizedEigenbasis
open EffectiveNebentypus AutomorphicLaplacian CuspidalZeroModeClosed
variable {q : ℕ} [NeZero q]

/-- The actual original simultaneous eigenbasis carries the complete literal-infinity coefficient laws,
including the rho(1)=0 alternative; no nonvanishing assertion discards oldforms. -/
theorem exists_basis (χ : DirichletCharacter ℂ q) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (closedSubmodule χ)) (lam : ι → ℝ) (μ : ℕ → ι → ℝ),
      (∀ i, 0≤lam i ∧ ∃ (hd : (e i).val ∈ Domain (character χ) (norm_character χ))
        (he : laplacian (character χ) (norm_character χ) ⟨(e i).val,hd⟩=(lam i:ℂ) • (e i).val),
        OriginalHeckeNormalization.Laws χ ⟨(e i).val,hd⟩ (lam i) he (fun p => μ p i)) ∧
      (∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
        let : Fact p.Prime := ⟨hp⟩
        ∀ i, χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ (e i).val=(μ p i:ℂ) • (e i).val) ∧
      ∀ L : ℝ, 0≤L → Finite {i : ι // lam i=L} := by
  classical
  obtain ⟨ι,e,lam,μ₀,hL,hB,hfinite⟩ := OriginalHeckeEigenbasis.exists_basis χ
  let μ : ℕ → ι → ℝ := fun p i => if h : p.Prime ∧ p.Coprime q then μ₀ ⟨p,h⟩ i else 0
  have hT : ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
      let : Fact p.Prime := ⟨hp⟩
      ∀ i, χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ (e i).val=(μ p i:ℂ) • (e i).val := by
    intro p hp hpq
    dsimp only
    intro i
    simpa only [μ,dite_eq_left (And.intro hp hpq)] using hB ⟨p,⟨hp,hpq⟩⟩ i
  refine ⟨ι,e,lam,μ,?_,hT,hfinite⟩
  intro i
  obtain ⟨hi,hd,he⟩ := hL i
  exact ⟨hi,hd,he,OriginalHeckeNormalization.laws χ ⟨(e i).val,hd⟩ (lam i) he
    (fun p => μ p i) (fun p hp hpq => hT p hp hpq i)⟩

end DirichletWeylBound.OriginalHeckeNormalizedEigenbasis
