module

public import LeanEval.Ore.Lie.ExcResidue.Q4DatumSS
public import LeanEval.Ore.Lie.ExcResidue.GaussTwo
public import LeanEval.Ore.Lie.F4.AdjointQuot

/-!
# Route P at `q = 4` with a general `S` (E8): commutator statement from the datum hypotheses
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall

variable {τ : Tag} {K : Type} [Field K] {m : ℕ} {node : Fin m → Fin τ.rank}

theorem q4ss_adjointQuotient [Finite K] (hp : IsPath τ m node) (hR : PathRootsOK τ node)
    {ε₀ : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hπ : PathHomSpec node ε₀ π)
    (hK : Nat.card K = 4)
    (lev : Kˣ → ModGL τ K)
    (hlev_mem : ∀ ζ, lev ζ ∈ torusGroup τ K)
    (hlev_mul : ∀ ζ ζ', lev ζ * lev ζ' = lev (ζ * ζ'))
    (hlev_one : lev 1 = 1)
    (hlev_act : ∀ (ζ : Kˣ) (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K (pathSet node) d →
      (lev ζ : Module.End K (RootModule τ K)) x = ((ζ ^ d : Kˣ) : K) • x)
    (hsplit : ∀ t ∈ torusGroup τ K, ∃ (ζ : Kˣ) (D : Matrix.SpecialLinearGroup (Fin (m + 1)) K),
      t = lev ζ * π D)
    (S : Matrix.SpecialLinearGroup (Fin (m + 1)) K)
    (hfpfO : ∀ ζ : Kˣ, ζ ≠ 1 → ∀ y ∈ oppRadical τ K (pathSet node),
      (lev ζ * π S) * y = y * (lev ζ * π S) → y = 1)
    (hfpfR : ∀ ζ : Kˣ, ζ ≠ 1 → ∀ y ∈ parabolicRadical τ K (pathSet node),
      (lev ζ * π S) * y = y * (lev ζ * π S) → y = 1)
    (hcov1 : ∀ A : Matrix.SpecialLinearGroup (Fin (m + 1)) K,
      ∃ P Q : Matrix.SpecialLinearGroup (Fin (m + 1)) K, A = P * S * P⁻¹ * (Q * S ^ (1 : ℤ) * Q⁻¹))
    (hcovm : ∀ A : Matrix.SpecialLinearGroup (Fin (m + 1)) K,
      ∃ P Q : Matrix.SpecialLinearGroup (Fin (m + 1)) K, A = P * S * P⁻¹ * (Q * S ^ (-1 : ℤ) * Q⁻¹))
    (ω₀ : adjointGroup τ K)
    (hω_lev : ∀ ζ, (ω₀ : ModGL τ K) * lev ζ * (ω₀ : ModGL τ K)⁻¹ = lev ζ⁻¹)
    (hω_S : (ω₀ : ModGL τ K) * (π S)⁻¹ * (ω₀ : ModGL τ K)⁻¹ = π S) :
    commutatorSet (AdjointQuotient τ K) = Set.univ := by
  classical
  ext gbar
  simp only [Set.mem_univ, iff_true]
  induction gbar using QuotientGroup.induction_on with
  | H g =>
  by_cases hgc : g ∈ Subgroup.center (adjointGroup τ K)
  · refine ⟨1, 1, ?_⟩
    have : (QuotientGroup.mk g : AdjointQuotient τ K) = 1 := (QuotientGroup.eq_one_iff g).2 hgc
    rw [this]; simp
  · have hcomm : g ∈ commutatorSet (adjointGroup τ K) := by
      refine rg_coset_mem_commutatorSet hp hR hπ (fun t ht => ?_) g (gauss_step1_vtu g hgc)
      obtain ⟨ζ, D, htD⟩ := hsplit t ht
      exact q4_datum_ss hp hπ hK lev hlev_mem hlev_mul hlev_one hlev_act S hfpfO hfpfR hcov1 hcovm
        ω₀ hω_lev hω_S t ζ D htD
    obtain ⟨a', b', hab⟩ := mem_commutatorSet_iff.1 hcomm
    refine ⟨QuotientGroup.mk a', QuotientGroup.mk b', ?_⟩
    rw [← hab]
    simp [commutatorElement_def]

end CFSG.LeanEval.Ore.ExcResidue
