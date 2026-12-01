module

public import LeanEval.Ore.Lie.ExcResidue.Q4Datum
public import LeanEval.Ore.Lie.ExcResidue.GaussTwo
public import LeanEval.Ore.Lie.F4.AdjointQuot

/-!
# Route P at `q = 4` (G2, E7): the commutator statement, from the torus inputs

`q4_commutator`: for `|K| = 4`, given the path data of the route-P Levi, the level-torus family
`lev`, the splitting of the torus and the inverter `ω₀`, every non-central `g ∈ adjointGroup τ K` is
a commutator.  `q4_adjointQuotient` passes to `AdjointQuotient τ K`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall

variable {τ : Tag} {K : Type} [Field K] {m : ℕ} {node : Fin m → Fin τ.rank}

theorem q4_commutator [Finite K] [CharP K 2] (hp : IsPath τ m node) (hR : PathRootsOK τ node)
    {ε₀ : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hπ : PathHomSpec node ε₀ π)
    (hK : Nat.card K = 4) (hm1 : 1 ≤ m) (hcop : Nat.Coprime (m + 1) (Nat.card K - 1))
    (mm : ℕ) (hmm : mm ≤ 2)
    (hrad : ∀ α ∈ parabolicRadicalRoots τ (pathSet node), parabolicDegree τ (pathSet node) α ≤ mm)
    (lev : Kˣ → ModGL τ K)
    (hlev_mem : ∀ ζ, lev ζ ∈ torusGroup τ K)
    (hlev_mul : ∀ ζ ζ', lev ζ * lev ζ' = lev (ζ * ζ'))
    (hlev_one : lev 1 = 1)
    (hlev_act : ∀ (ζ : Kˣ) (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K (pathSet node) d →
      (lev ζ : Module.End K (RootModule τ K)) x = ((ζ ^ d : Kˣ) : K) • x)
    (hsplit : ∀ t ∈ torusGroup τ K, ∃ (ζ : Kˣ) (D : Matrix.SpecialLinearGroup (Fin (m + 1)) K),
      t = lev ζ * π D)
    (ω₀ : adjointGroup τ K)
    (hω_lev : ∀ ζ, (ω₀ : ModGL τ K) * lev ζ * (ω₀ : ModGL τ K)⁻¹ = lev ζ⁻¹)
    (hω_S : (ω₀ : ModGL τ K) * (π (twProd K m (chainWord m)))⁻¹ * (ω₀ : ModGL τ K)⁻¹ =
      π (twProd K m (chainWord m)))
    (g : adjointGroup τ K) (hg : g ∉ Subgroup.center (adjointGroup τ K)) :
    g ∈ commutatorSet (adjointGroup τ K) := by
  refine rg_coset_mem_commutatorSet hp hR hπ (fun t ht => ?_) g (gauss_step1_vtu g hg)
  obtain ⟨ζ, D, htD⟩ := hsplit t ht
  exact q4_datum hp hπ hK hm1 hcop mm hmm hrad lev hlev_mem hlev_mul hlev_one hlev_act ω₀ hω_lev
    hω_S t ζ D htD

theorem q4_adjointQuotient [Finite K] [CharP K 2] (hp : IsPath τ m node) (hR : PathRootsOK τ node)
    {ε₀ : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hπ : PathHomSpec node ε₀ π)
    (hK : Nat.card K = 4) (hm1 : 1 ≤ m) (hcop : Nat.Coprime (m + 1) (Nat.card K - 1))
    (mm : ℕ) (hmm : mm ≤ 2)
    (hrad : ∀ α ∈ parabolicRadicalRoots τ (pathSet node), parabolicDegree τ (pathSet node) α ≤ mm)
    (lev : Kˣ → ModGL τ K)
    (hlev_mem : ∀ ζ, lev ζ ∈ torusGroup τ K)
    (hlev_mul : ∀ ζ ζ', lev ζ * lev ζ' = lev (ζ * ζ'))
    (hlev_one : lev 1 = 1)
    (hlev_act : ∀ (ζ : Kˣ) (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K (pathSet node) d →
      (lev ζ : Module.End K (RootModule τ K)) x = ((ζ ^ d : Kˣ) : K) • x)
    (hsplit : ∀ t ∈ torusGroup τ K, ∃ (ζ : Kˣ) (D : Matrix.SpecialLinearGroup (Fin (m + 1)) K),
      t = lev ζ * π D)
    (ω₀ : adjointGroup τ K)
    (hω_lev : ∀ ζ, (ω₀ : ModGL τ K) * lev ζ * (ω₀ : ModGL τ K)⁻¹ = lev ζ⁻¹)
    (hω_S : (ω₀ : ModGL τ K) * (π (twProd K m (chainWord m)))⁻¹ * (ω₀ : ModGL τ K)⁻¹ =
      π (twProd K m (chainWord m))) :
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
  · have hcomm := q4_commutator hp hR hπ hK hm1 hcop mm hmm hrad lev hlev_mem hlev_mul hlev_one
      hlev_act hsplit ω₀ hω_lev hω_S g hgc
    obtain ⟨a', b', hab⟩ := mem_commutatorSet_iff.1 hcomm
    refine ⟨QuotientGroup.mk a', QuotientGroup.mk b', ?_⟩
    rw [← hab]
    simp [commutatorElement_def]

end CFSG.LeanEval.Ore.ExcResidue
