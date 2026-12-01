module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EvenPeriodicCriticalGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterStripReciprocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteRowCriticalGrowth
open Complex FiniteRowCharacterProjection PeriodicRowLFunction

lemma exists_reciprocal_bound (q : ℕ+) (ψ : DirichletCharacter ℂ q) : ∃ C : ℝ, 0<C ∧
    ∀ σ t : ℝ, 1/2≤σ → σ≤3/4 → 1≤|t| →
      ‖(ψ.LFunction (2*((σ:ℂ)+I*(t:ℂ))))⁻¹‖≤C*(1+|t|)^13 := by
  obtain ⟨D,hD,hd⟩ := CharacterStripReciprocal.exists_bound q ψ
  refine ⟨D*2^13,by positivity,?_⟩
  intro σ t hσ hσ1 ht
  have he : 1+((2*σ-1:ℝ):ℂ)+I*((2*t:ℝ):ℂ)=2*((σ:ℂ)+I*(t:ℂ)) := by push_cast; ring
  have hh := hd (2*σ-1) (2*t) (by linarith) (by linarith) (by rw [abs_mul]; norm_num; linarith)
  rw [he] at hh
  calc
    _ ≤ D*(1+|2*t|)^13 := hh
    _ ≤ D*(2*(1+|t|))^13 := by gcongr; rw [abs_mul]; norm_num; linarith
    _ = _ := by ring

lemma exists_bound (q : ℕ+) (K : ZMod q → ZMod q → ℂ)
    (hK : ∀ ψ : DirichletCharacter ℂ q, Function.Even (mass q (project q K ψ))) :
    ∃ C : ℝ, 0<C ∧ ∀ σ t : ℝ, 1/2≤σ → σ≤3/4 → 1≤|t| →
      ‖(Gammaℝ (2*((σ:ℂ)+I*(t:ℂ))-1)/Gammaℝ (2*((σ:ℂ)+I*(t:ℂ))))*
        FiniteRowContinuation.continued q K (2*((σ:ℂ)+I*(t:ℂ)))‖≤C*(1+|t|)^15 := by
  classical
  choose C hC hc using fun ψ : DirichletCharacter ℂ q=>
    EvenPeriodicCriticalGrowth.exists_bound q (mass q (project q K ψ)) (hK ψ)
  choose D hD hd using fun ψ : DirichletCharacter ℂ q=>exists_reciprocal_bound q ψ
  have hsum : 0≤∑ ψ : DirichletCharacter ℂ q,C ψ*D ψ :=
    Finset.sum_nonneg (fun ψ _=>mul_nonneg (hC ψ).le (hD ψ).le)
  refine ⟨(∑ ψ : DirichletCharacter ℂ q,C ψ*D ψ)+1,by positivity,?_⟩
  intro σ t hσ hσ1 ht
  unfold FiniteRowContinuation.continued
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ ψ : DirichletCharacter ℂ q,
      ‖(Gammaℝ (2*((σ:ℂ)+I*(t:ℂ))-1)/Gammaℝ (2*((σ:ℂ)+I*(t:ℂ))))*
        (ZMod.LFunction (mass q (project q K ψ)) (2*((σ:ℂ)+I*(t:ℂ))-1)/
          ψ.LFunction (2*((σ:ℂ)+I*(t:ℂ))))‖ := norm_sum_le _ _
    _ ≤ ∑ ψ : DirichletCharacter ℂ q,(C ψ*D ψ)*(1+|t|)^15 := by
      apply Finset.sum_le_sum
      intro ψ hψ
      have hCψ := (hC ψ).le
      rw [←mul_div_assoc,div_eq_mul_inv,norm_mul]
      calc
        _ ≤ (C ψ*(1+|t|)^2)*(D ψ*(1+|t|)^13) :=
          mul_le_mul (hc ψ σ t hσ hσ1 ht) (hd ψ σ t hσ hσ1 ht) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ = (∑ ψ : DirichletCharacter ℂ q,C ψ*D ψ)*(1+|t|)^15 := by rw [Finset.sum_mul]
    _ ≤ _ := by gcongr; linarith

end DirichletWeylBound.FiniteRowCriticalGrowth
