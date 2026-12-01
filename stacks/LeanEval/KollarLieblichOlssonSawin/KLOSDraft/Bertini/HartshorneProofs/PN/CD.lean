module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.ConeDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.Irred
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.MinPr
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.CDDim

set_option maxSynthPendingDepth 3

/-!
# (CD): connectedness in dimension for the completed cone

For a proper homogeneous ideal `J` of `S = K[X₀,…,X_N]` with completed cone `B_J = Ŝ / JŜ`, this
file compares `Spec B_J` with the projective variety `V₊(J)`: connectedness in dimension `c + 1`
of the former is equivalent to connectedness in dimension `c` of the latter, and component
dimensions of `V₊(J)` transfer to the minimal primes of `B_J`.  This is the "CD" input of the
Hartshorne-connectedness part of the Bertini chain; it combines the minimal-prime description
(`MinPr`), the dimension formulas (`Dim`, `ConeDim`) and the chain criterion (`CDDim`).

## Main results
* `KLOS.Bertini.Hartshorne.PN.topConnDim_coneRing_iff` : `Spec B_J` is connected in dimension
  `c + 1` iff `V₊(J)` is connected in dimension `c`.
* `KLOS.Bertini.Hartshorne.PN.coneRing_minimalPrimes_dim` : if all components of `V₊(J)` have
  dimension `m`, every minimal prime `P` of `B_J` has `dim B_J / P = m + 1`.
* `KLOS.Bertini.Hartshorne.PN.coneRing_minimalPrimes_dim_ge` : the analogous lower bound.
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {N : ℕ}

/-- **(CD) Connectedness in dimension, cone versus base.**  For a proper homogeneous ideal `J`,
the completed cone `Spec B_J` is connected in dimension `c + 1` iff `V₊(J)` is connected in
dimension `c`.  Proof: apply `topConnDim_iff_chain` on both sides; by `minimalPrimes_coneRing`
the irreducible components of `Spec B_J` are the `V(qB_J)` for `q` minimal over `J`, and those of
`V₊(J)` the `V₊(q)` for the `q ≠ irr` among them (`q = irr` is minimal iff `V₊(J) = ∅`, in which
case both sides are false); intersections `V(qB_J) ∩ V(q'B_J) = V((q + q')B_J)` have dimension
`dim S/(q+q')` (`coneRing_dim`), and `V₊(q) ∩ V₊(q') = V₊(q + q')` has dimension `dim S/(q+q') - 1`
or is empty (`dim_projZeroLocus_add_one`); also `dim Spec B_J = dim S/J = dim V₊(J) + 1`. -/
theorem topConnDim_coneRing_iff (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N))
    (hJ1 : J ≠ ⊤) (c : ℕ) :
    TopConnDim (PrimeSpectrum (coneRing K N J)) (c + 1) ↔ TopConnDim (projZeroLocus K N J) c := by
  rw [topConnDim_iff_chain (X := PrimeSpectrum (coneRing K N J)) (c + 1),
    topConnDim_iff_chain (X := projZeroLocus K N J) c]
  have hdimX : topologicalKrullDim (PrimeSpectrum (coneRing K N J)) = ringKrullDim (S K N ⧸ J) := by
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, coneRing_dim J hJ hJ1]
  by_cases hne : (projZeroLocus K N J).Nonempty
  · have hY : Nonempty (projZeroLocus K N J) := hne.to_subtype
    have hdimY := dim_projZeroLocus_add_one J hJ hne
    have hdim : ((c + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (PrimeSpectrum (coneRing K N J)) ↔
        (c : WithBot ℕ∞) ≤ topologicalKrullDim (projZeroLocus K N J) := by
      rw [hdimX, ← hdimY]; exact withBot_add_one_le_iff c _
    have hchain :
        (∀ C₁ ∈ irreducibleComponents (PrimeSpectrum (coneRing K N J)),
          ∀ C₂ ∈ irreducibleComponents (PrimeSpectrum (coneRing K N J)),
          Relation.ReflTransGen
            (fun A B : Set (PrimeSpectrum (coneRing K N J)) =>
              A ∈ irreducibleComponents (PrimeSpectrum (coneRing K N J)) ∧
              B ∈ irreducibleComponents (PrimeSpectrum (coneRing K N J)) ∧
              ((c + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (A ∩ B : Set _)) C₁ C₂) ↔
        (∀ C₁ ∈ irreducibleComponents (projZeroLocus K N J),
          ∀ C₂ ∈ irreducibleComponents (projZeroLocus K N J),
          Relation.ReflTransGen
            (fun A B : Set (projZeroLocus K N J) =>
              A ∈ irreducibleComponents (projZeroLocus K N J) ∧
              B ∈ irreducibleComponents (projZeroLocus K N J) ∧
              (c : WithBot ℕ∞) ≤ topologicalKrullDim (A ∩ B : Set _)) C₁ C₂) := by
      rw [forall_rtg_iff (coneZeroLocus J) _ (coneZeroLocus_injOn hJ hJ1) _
          (irreducibleComponents_cone J hJ hJ1) _ (fun _ _ h => h.2.1),
        forall_rtg_iff (projSub J) _ (projSub_injOn hJ hne) _
          (irreducibleComponents_projZeroLocus hJ hne) _ (fun _ _ h => h.2.1)]
      have hrel : ∀ a b : Ideal (S K N),
          (a ∈ J.minimalPrimes ∧ b ∈ J.minimalPrimes ∧
            (coneZeroLocus J a ∈ irreducibleComponents (PrimeSpectrum (coneRing K N J)) ∧
              coneZeroLocus J b ∈ irreducibleComponents (PrimeSpectrum (coneRing K N J)) ∧
              ((c + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (coneZeroLocus J a ∩ coneZeroLocus J b : Set _))) ↔
          (a ∈ J.minimalPrimes ∧ b ∈ J.minimalPrimes ∧
            (projSub J a ∈ irreducibleComponents (projZeroLocus K N J) ∧
              projSub J b ∈ irreducibleComponents (projZeroLocus K N J) ∧
              (c : WithBot ℕ∞) ≤ topologicalKrullDim (projSub J a ∩ projSub J b : Set _))) := by
        intro a b
        refine and_congr_right fun ha => and_congr_right fun hb => ?_
        have hX : ∀ x ∈ J.minimalPrimes,
            coneZeroLocus J x ∈ irreducibleComponents (PrimeSpectrum (coneRing K N J)) := fun x hx => by
          rw [irreducibleComponents_cone J hJ hJ1]; exact ⟨x, hx, rfl⟩
        have hY' : ∀ x ∈ J.minimalPrimes,
            projSub J x ∈ irreducibleComponents (projZeroLocus K N J) := fun x hx => by
          rw [irreducibleComponents_projZeroLocus hJ hne]; exact ⟨x, hx, rfl⟩
        have hab : a ⊔ b ≥ J := le_sup_of_le_left ha.1.2
        rw [and_iff_right (hX a ha), and_iff_right (hX b hb), and_iff_right (hY' a ha),
          and_iff_right (hY' b hb), coneZeroLocus_inter, projSub_inter,
          topologicalKrullDim_coneZeroLocus hab, topologicalKrullDim_projSub hab]
        exact coneDim_iff_projDim ((isHomogeneous_of_mem_minimalPrimes hJ ha).sup
          (isHomogeneous_of_mem_minimalPrimes hJ hb)) hab c
      have hfun := funext fun a => funext fun b => propext (hrel a b)
      rw [hfun]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨hY, hdim.1 h1, hchain.1 h2⟩
    · rintro ⟨-, h1, h2⟩
      have h1' := hdim.2 h1
      refine ⟨?_, h1', hchain.2 h2⟩
      by_contra hX
      rw [not_nonempty_iff] at hX
      exact not_le_topologicalKrullDim_of_isEmpty (c + 1) h1'
  · have hdimle := ringKrullDim_le_zero_of_projZeroLocus_empty hJ hne
    constructor
    · rintro ⟨-, h1, -⟩
      rw [hdimX] at h1
      exact absurd (h1.trans hdimle) (not_le_of_gt (by exact_mod_cast Nat.succ_pos c))
    · rintro ⟨h, -⟩
      exact absurd (Set.nonempty_coe_sort.1 h) hne

/-- **Component dimensions of the completed cone.**  If all irreducible components of `V₊(J)`
have dimension `m` (and `V₊(J) ≠ ∅`), then every minimal prime `P` of `B_J` has
`dim B_J / P = m + 1`. -/
theorem coneRing_minimalPrimes_dim (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N))
    (hJ1 : J ≠ ⊤) (hne : (projZeroLocus K N J).Nonempty) (m : ℕ)
    (hm : ∀ C ∈ irreducibleComponents (projZeroLocus K N J), topologicalKrullDim C = m) :
    ∀ P ∈ minimalPrimes (coneRing K N J), ringKrullDim (coneRing K N J ⧸ P) = (m + 1 : ℕ) := by
  intro P hP
  rw [minimalPrimes_coneRing J hJ hJ1] at hP
  obtain ⟨q, hq, rfl⟩ := hP
  have hqh := isHomogeneous_of_mem_minimalPrimes hJ hq
  have hq1 : q ≠ ⊤ := hq.1.1.ne_top
  show ringKrullDim (coneRing K N J ⧸ coneIdealB J q) = _
  rw [ringKrullDim_quot_coneIdealB hq.1.2, coneRing_dim q hqh hq1]
  have hC : projSub J q ∈ irreducibleComponents (projZeroLocus K N J) := by
    rw [irreducibleComponents_projZeroLocus hJ hne]; exact ⟨q, hq, rfl⟩
  have h1 := hm _ hC
  rw [topologicalKrullDim_projSub hq.1.2] at h1
  obtain ⟨y, -⟩ := exists_point hJ hne hq
  have hne' : (projZeroLocus K N q).Nonempty := by
    obtain ⟨y, hy⟩ := exists_point hJ hne hq
    exact ⟨y.1, mem_projZeroLocus_iff.2 hy.ge⟩
  rw [← dim_projZeroLocus_add_one q hqh hne', h1]
  push_cast
  rfl

/-- **Lower bound for component dimensions of the completed cone.**  If all irreducible components
of `V₊(J)` have dimension `≥ n` (and `V₊(J) ≠ ∅`), then every minimal prime `P` of `B_J` has
`dim B_J / P ≥ n + 1`. -/
theorem coneRing_minimalPrimes_dim_ge (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N))
    (hJ1 : J ≠ ⊤) (hne : (projZeroLocus K N J).Nonempty) (n : ℕ)
    (hn : ∀ C ∈ irreducibleComponents (projZeroLocus K N J), (n : WithBot ℕ∞) ≤ topologicalKrullDim C) :
    ∀ P ∈ minimalPrimes (coneRing K N J), ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (coneRing K N J ⧸ P) := by
  intro P hP
  rw [minimalPrimes_coneRing J hJ hJ1] at hP
  obtain ⟨q, hq, rfl⟩ := hP
  have hqh := isHomogeneous_of_mem_minimalPrimes hJ hq
  have hq1 : q ≠ ⊤ := hq.1.1.ne_top
  show _ ≤ ringKrullDim (coneRing K N J ⧸ coneIdealB J q)
  rw [ringKrullDim_quot_coneIdealB hq.1.2, coneRing_dim q hqh hq1]
  have hC : projSub J q ∈ irreducibleComponents (projZeroLocus K N J) := by
    rw [irreducibleComponents_projZeroLocus hJ hne]; exact ⟨q, hq, rfl⟩
  have h1 := hn _ hC
  rw [topologicalKrullDim_projSub hq.1.2] at h1
  have hne' : (projZeroLocus K N q).Nonempty := by
    obtain ⟨y, hy⟩ := exists_point hJ hne hq
    exact ⟨y.1, mem_projZeroLocus_iff.2 hy.ge⟩
  rw [← dim_projZeroLocus_add_one q hqh hne']
  push_cast
  exact add_le_add_left h1 1 |>.trans_eq (by rfl) |> fun h => by simpa using h

end KLOS.Bertini.Hartshorne.PN

end
