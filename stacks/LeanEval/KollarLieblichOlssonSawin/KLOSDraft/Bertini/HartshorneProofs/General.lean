module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Assembly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.TopComp

set_option maxSynthPendingDepth 3

/-!
# Hartshorne's connectedness theorem for hyperplane sections in `ℙ^{N-1}`, general form

`connDim_hyperplane_section_gen` is `connDim_hyperplane_section_aux` without the hypotheses that
`V₊(J)` is equidimensional and `dim (V₊(J) ∩ V₊(ℓ)) = dim V₊(J) - 1`: only
`dim V₊(J + (ℓ)) ≥ e + 1` is assumed and the conclusion is connectedness in dimension
`min (c - 1) e`.  Equidimensionality is replaced by `min_le_dim_of_mem_irreducibleComponents`,
which bounds the dimensions of the components of a space connected in dimension `c`.
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {N : ℕ}

/-- The dimension of a nonempty projective zero locus is a natural number. -/
theorem exists_dim_projZeroLocus_eq_natCast (I : Ideal (S K N)) (hI : I.IsHomogeneous (grading K N))
    (hne : (projZeroLocus K N I).Nonempty) :
    ∃ d : ℕ, topologicalKrullDim (projZeroLocus K N I) = d := by
  have h := dim_projZeroLocus_add_one I hI hne
  have hle : ringKrullDim (S K N ⧸ I) ≤ N := by
    refine (ringKrullDim_quotient_le I).trans ?_
    simp [S, ringKrullDim_eq_zero_of_field]
  have hbot : topologicalKrullDim (projZeroLocus K N I) ≠ ⊥ := by
    obtain ⟨x, hx⟩ := hne
    haveI : Nonempty (IrreducibleCloseds (projZeroLocus K N I)) :=
      ⟨⟨closure {(⟨x, hx⟩ : projZeroLocus K N I)}, isIrreducible_singleton.closure,
        isClosed_closure⟩⟩
    exact Order.krullDim_ne_bot_iff.mpr inferInstance
  obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.1 hbot
  induction y using ENat.recTopCoe with
  | top =>
    exfalso
    rw [← hy] at h
    rw [← h] at hle
    have : (((⊤ : ℕ∞) : WithBot ℕ∞) + 1) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
      rw [← WithBot.coe_one, ← WithBot.coe_add]; simp
    rw [this] at hle
    exact absurd (by exact_mod_cast hle : (⊤ : ℕ∞) ≤ (N : ℕ∞)) (by simp)
  | coe n => exact ⟨n, hy.symm⟩

/-- **Hartshorne's connectedness theorem for hyperplane sections in `ℙ^{N-1}`, general form.**
`V₊(J) ⊆ ℙ` connected in dimension `c ≥ 1`, `ℓ` a linear form with `dim V₊(J + (ℓ)) ≥ e + 1`.
Then `V₊(J + (ℓ))` is connected in dimension `min (c - 1) e`. -/
theorem connDim_hyperplane_section_gen (J : Ideal (S K N)) (ℓ : S K N)
    (hJ : J.IsHomogeneous (grading K N)) (hJ1 : J ≠ ⊤) (hℓ : ℓ ∈ grading K N 1)
    [IsLocalRing (coneRing K N J)] [IsNoetherianRing (coneRing K N J)]
    [IsAdicComplete (maximalIdeal (coneRing K N J)) (coneRing K N J)]
    {c e : ℕ} (hc : 1 ≤ c)
    (he : ((e + 1 : ℕ) : WithBot ℕ∞) ≤
      topologicalKrullDim (projZeroLocus K N (J ⊔ Ideal.span {ℓ})))
    (hY : TopConnDim (projZeroLocus K N J) c) :
    TopConnDim (projZeroLocus K N (J ⊔ Ideal.span {ℓ})) (min (c - 1) e) := by
  have hne : (projZeroLocus K N J).Nonempty :=
    Set.nonempty_coe_sort.1 hY.connectedSpace.toNonempty
  have hℓirr : ℓ ∈ irr K N :=
    HomogeneousIdeal.mem_irrelevant_of_mem (grading K N) Nat.one_pos hℓ
  have hf := mk_toShat_mem_maximalIdeal J hℓirr
  have hJℓ : (J ⊔ Ideal.span {ℓ}).IsHomogeneous (grading K N) :=
    hJ.sup (Ideal.homogeneous_span _ _ (by simpa using ⟨1, hℓ⟩))
  have hZne : (projZeroLocus K N (J ⊔ Ideal.span {ℓ})).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at he
    have : topologicalKrullDim (↥(∅ : Set (Pn K N))) = ⊥ :=
      Order.krullDim_eq_bot_iff.2 ⟨fun t => (IsEmpty.false t.2.1.nonempty.some)⟩
    rw [this] at he
    simp at he
  have hJℓ1 : J ⊔ Ideal.span {ℓ} ≠ ⊤ := by
    intro h
    rw [h] at hZne
    obtain ⟨x, hx⟩ := hZne
    have h1 : (1 : S K N) ∈ x.asHomogeneousIdeal.toIdeal :=
      hx (Submodule.mem_top (x := (1 : S K N)))
    exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hsub : projZeroLocus K N (J ⊔ Ideal.span {ℓ}) ⊆ projZeroLocus K N J :=
    fun x hx a ha => hx (Ideal.mem_sup_left ha)
  by_cases hEq : projZeroLocus K N (J ⊔ Ideal.span {ℓ}) = projZeroLocus K N J
  · rw [hEq]; exact hY.mono (by omega)
  obtain ⟨d, hd⟩ := exists_dim_projZeroLocus_eq_natCast _ hJℓ hZne
  obtain ⟨dX, hdX⟩ := exists_dim_projZeroLocus_eq_natCast J hJ hne
  have hdimJℓ : ringKrullDim (S K N ⧸ (J ⊔ Ideal.span {ℓ})) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [← dim_projZeroLocus_add_one _ hJℓ hZne, hd]; push_cast; rfl
  have hed : e + 1 ≤ d := by rw [hd] at he; exact_mod_cast he
  have he' : ringKrullDim (coneRing K N J ⧸
      Ideal.span {Ideal.Quotient.mk (J.map (toShat K N)) (toShat K N ℓ)}) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv (coneRingQuotEquiv J ℓ), coneRing_dim _ hJℓ hJℓ1, hdimJℓ]
  have hZcl : IsClosed (Subtype.val ⁻¹' projZeroLocus K N (J ⊔ Ideal.span {ℓ}) :
      Set (projZeroLocus K N J)) :=
    (ProjectiveSpectrum.isClosed_zeroLocus _ _).preimage continuous_subtype_val
  have hZne' : (Subtype.val ⁻¹' projZeroLocus K N (J ⊔ Ideal.span {ℓ}) :
      Set (projZeroLocus K N J)) ≠ Set.univ := by
    intro h
    apply hEq
    refine Set.Subset.antisymm hsub fun x hx => ?_
    exact Set.eq_univ_iff_forall.1 h ⟨x, hx⟩
  have hZd : topologicalKrullDim (Subtype.val ⁻¹' projZeroLocus K N (J ⊔ Ideal.span {ℓ}) :
      Set (projZeroLocus K N J)) = d := by
    rw [topologicalKrullDim_preimage_val hsub, hd]
  have hfin : topologicalKrullDim (projZeroLocus K N J) < ⊤ := by
    rw [hdX]; exact WithBot.coe_lt_coe.2 (ENat.coe_lt_top _)
  have hcompTop := min_le_dim_of_mem_irreducibleComponents hY hfin hZcl hZne' hZd
  have hcomp : ∀ P ∈ minimalPrimes (coneRing K N J),
      ((min (c + 1) (d + 1) + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (coneRing K N J ⧸ P) :=
    coneRing_minimalPrimes_dim_ge J hJ hJ1 hne _ hcompTop
  have hc' : TopConnDim (PrimeSpectrum (coneRing K N J)) (c + 1) :=
    (topConnDim_coneRing_iff J hJ hJ1 c).2 hY
  have hloc := KLOS.Bertini.Hartshorne.isConnectedInDim_quotient_span_singleton
    (A := coneRing K N J) _ hf he' hcomp hc'
  have h2 : TopConnDim (PrimeSpectrum (coneRing K N (J ⊔ Ideal.span {ℓ})))
      (min (c - 1) e + 1) :=
    (TopConnDim.of_ringEquiv (coneRingQuotEquiv J ℓ) hloc).mono (by omega)
  exact (topConnDim_coneRing_iff _ hJℓ hJℓ1 _).1 h2

end KLOS.Bertini.Hartshorne.PN

end
