module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicLaplacianResolvent
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroModeClosed
public import Mathlib.Topology.MetricSpace.Contracting

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalResolventParameter
open HyperbolicQuotient CompactQuotientL2 AutomorphicVariationalResolvent
open AutomorphicLaplacianResolvent
variable {q : ℕ} [NeZero q] (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)

/-- The resolvent identity uses the actual full operator domain and both genuine inverses. -/
theorem resolvent_identity (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu)
    (f : DomainL2 q) :
    resolvent ρ hρ lam hlam f = resolvent ρ hρ mu hmu f +
      ((mu-lam : ℝ) : ℂ) • resolvent ρ hρ mu hmu (resolvent ρ hρ lam hlam f) := by
  have h := resolvent_left_inverse ρ hρ mu hmu (resolventLift ρ hρ lam hlam f)
  have he : AutomorphicLaplacian.laplacian ρ hρ (resolventLift ρ hρ lam hlam f) =
      f - (lam : ℂ) • resolvent ρ hρ lam hlam f :=
    (resolvent_domain ρ hρ lam hlam f).choose_spec
  rw [he] at h
  change resolvent ρ hρ mu hmu (f - (lam : ℂ) • resolvent ρ hρ lam hlam f +
    (mu : ℂ) • resolvent ρ hρ lam hlam f) = _ at h
  have ha (u : DomainL2 q) : f - (lam : ℂ) • u + (mu : ℂ) • u =
      f + ((mu-lam : ℝ) : ℂ) • u := by
    rw [Complex.ofReal_sub, sub_smul]
    module
  rw [ha, map_add, map_smul] at h
  exact h.symm

/-- A fixed point of a strict affine contraction lies in every closed invariant submodule
that contains its constant term. -/
theorem fixedPoint_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (S : Submodule ℂ E) (hS : IsClosed (S : Set E))
    (T : E →L[ℂ] E) (hT : ‖T‖ < 1) (hTS : ∀ x ∈ S, T x ∈ S)
    (b : E) (hb : b ∈ S) (u : E) (hu : b + T u = u) : u ∈ S := by
  let A : E → E := fun x => b + T x
  have hc : ContractingWith ‖T‖₊ A := by
    refine ⟨hT, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [A, dist_add_left] using T.lipschitzWith.dist_le_mul x y
  have hm : Set.MapsTo A (S : Set E) S := fun x hx => S.add_mem hb (hTS x hx)
  obtain ⟨v, hv, hfix, _⟩ := ContractingWith.exists_fixedPoint' hS.isComplete hm
    (hc.restrict hm) (S.zero_mem) (edist_ne_top 0 (A 0))
  exact (hc.fixedPoint_unique' (show Function.IsFixedPt A u from hu) hfix) ▸ hv

/-- Actual invariance at a larger parameter transfers down using its sharp coercive bound. -/
theorem invariant_of_larger (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu)
    (hle : lam ≤ mu) (S : Submodule ℂ (DomainL2 q)) (hS : IsClosed (S : Set (DomainL2 q)))
    (hmuS : ∀ f ∈ S, resolvent ρ hρ mu hmu f ∈ S) :
    ∀ f ∈ S, resolvent ρ hρ lam hlam f ∈ S := by
  intro f hf
  let T := ((mu-lam : ℝ) : ℂ) • resolvent ρ hρ mu hmu
  have hT : ‖T‖ < 1 := by
    have hnon : 0 ≤ mu-lam := sub_nonneg.mpr hle
    calc
      ‖T‖ = (mu-lam) * ‖resolvent ρ hρ mu hmu‖ := by
        dsimp only [T]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon]
      _ ≤ (mu-lam) * (1/mu) := mul_le_mul_of_nonneg_left (norm_resolvent_le ρ hρ mu hmu) hnon
      _ < 1 := by rw [← div_eq_mul_one_div, div_lt_one hmu]; linarith
  apply fixedPoint_mem S hS T hT
    (fun x hx => S.smul_mem _ (hmuS x hx)) (resolvent ρ hρ mu hmu f) (hmuS f hf)
  exact (resolvent_identity ρ hρ lam mu hlam hmu f).symm

/-- Concrete reduction for the unchanged original cuspidal space: parameter six suffices. -/
theorem cuspidal_one_of_six (χ : DirichletCharacter ℂ q)
    (h6 : ∀ f ∈ CuspidalZeroModeClosed.closedSubmodule χ,
      resolvent (EffectiveNebentypus.character χ) (EffectiveNebentypus.norm_character χ)
        6 (by norm_num) f ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    ∀ f ∈ CuspidalZeroModeClosed.closedSubmodule χ,
      resolvent (EffectiveNebentypus.character χ) (EffectiveNebentypus.norm_character χ)
        1 zero_lt_one f ∈ CuspidalZeroModeClosed.closedSubmodule χ := by
  exact invariant_of_larger (EffectiveNebentypus.character χ)
    (EffectiveNebentypus.norm_character χ) 1 6 zero_lt_one (by norm_num) (by norm_num)
    (CuspidalZeroMode.zeroModeSubmodule χ) (CuspidalZeroModeClosed.isClosed χ) h6

end DirichletWeylBound.OriginalResolventParameter
