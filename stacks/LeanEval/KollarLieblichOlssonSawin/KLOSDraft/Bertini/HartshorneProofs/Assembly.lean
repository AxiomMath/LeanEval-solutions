module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.TopAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.CD

set_option maxSynthPendingDepth 3

/-!
# Hartshorne's connectedness theorem for hyperplane sections of closed subsets of `ℙ^{N-1}`

`connDim_hyperplane_section`: `V₊(J) ⊆ ℙ` equidimensional of dimension `m ≥ 2`, `ℓ` a linear form with
`dim (V₊(J) ∩ V₊(ℓ)) = m - 1`; if `V₊(J)` is connected in dimension `c ≥ 1` then
`V₊(J) ∩ V₊(ℓ)` is connected in dimension `min (c-1) (m-2)`.  It is proved from the local theorem
(`Hartshorne.isConnectedInDim_quotient_span_singleton`) applied to the completed cone
`B_J = Ŝ/JŜ` and `f = ℓ`, and the dictionary `topConnDim_coneRing_iff`.
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {N : ℕ}

theorem toShat_mem_maximalIdeal {a : S K N} (ha : a ∈ irr K N) :
    toShat K N a ∈ maximalIdeal (Shat K N) := by
  have h1 : algebraMap (S K N) (Sloc K N) a ∈ maximalIdeal (Sloc K N) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Sloc K N) (irr K N) _).2 ha
  rw [AdicCompletion.maximalIdeal_eq_map_of_fg (maximalIdeal (Sloc K N)).fg_of_isNoetherianRing]
  exact Ideal.mem_map_of_mem _ h1

theorem map_mk_span_eq (J : Ideal (S K N)) (ℓ : S K N) :
    Ideal.span {Ideal.Quotient.mk (J.map (toShat K N)) (toShat K N ℓ)} =
      (Ideal.span {toShat K N ℓ}).map (Ideal.Quotient.mk (J.map (toShat K N))) := by
  rw [Ideal.map_span, Set.image_singleton]

theorem map_sup_span_eq (J : Ideal (S K N)) (ℓ : S K N) :
    J.map (toShat K N) ⊔ Ideal.span {toShat K N ℓ} = (J ⊔ Ideal.span {ℓ}).map (toShat K N) := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]

/-- `B_J / (ℓ) ≃ B_{J + (ℓ)}`. -/
def coneRingQuotEquiv (J : Ideal (S K N)) (ℓ : S K N) :
    (coneRing K N J ⧸ Ideal.span {Ideal.Quotient.mk (J.map (toShat K N)) (toShat K N ℓ)}) ≃+*
      coneRing K N (J ⊔ Ideal.span {ℓ}) :=
  (Ideal.quotEquivOfEq (map_mk_span_eq J ℓ)).trans
    ((DoubleQuot.quotQuotEquivQuotSup (J.map (toShat K N)) (Ideal.span {toShat K N ℓ})).trans
      (Ideal.quotEquivOfEq (map_sup_span_eq J ℓ)))

/-- `ℓ ∈ irr` gives an element of the maximal ideal of `B_J`. -/
theorem mk_toShat_mem_maximalIdeal (J : Ideal (S K N)) [IsLocalRing (coneRing K N J)] {ℓ : S K N}
    (hℓ : ℓ ∈ irr K N) :
    Ideal.Quotient.mk (J.map (toShat K N)) (toShat K N ℓ) ∈ maximalIdeal (coneRing K N J) := by
  have hx := toShat_mem_maximalIdeal hℓ
  have hmax : ((maximalIdeal (coneRing K N J)).comap (Ideal.Quotient.mk (J.map (toShat K N)))).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have := IsLocalRing.eq_maximalIdeal hmax
  rw [← Ideal.mem_comap, this]
  exact hx

/-- **Hartshorne's connectedness theorem for hyperplane sections in `ℙ^{N-1}`** (assuming the three
standard facts that `B_J` is a complete Noetherian local ring, available as instances). -/
theorem connDim_hyperplane_section_aux (J : Ideal (S K N)) (ℓ : S K N)
    (hJ : J.IsHomogeneous (grading K N)) (hJ1 : J ≠ ⊤) (hℓ : ℓ ∈ grading K N 1)
    [IsLocalRing (coneRing K N J)] [IsNoetherianRing (coneRing K N J)]
    [IsAdicComplete (maximalIdeal (coneRing K N J)) (coneRing K N J)]
    {m c : ℕ} (hm : 2 ≤ m) (hc : 1 ≤ c)
    (hequi : ∀ C ∈ irreducibleComponents (projZeroLocus K N J), topologicalKrullDim C = m)
    (hZ : topologicalKrullDim (projZeroLocus K N (J ⊔ Ideal.span {ℓ})) + 1 = m)
    (hY : TopConnDim (projZeroLocus K N J) c) :
    TopConnDim (projZeroLocus K N (J ⊔ Ideal.span {ℓ})) (min (c - 1) (m - 2)) := by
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
    rw [h] at hZ
    have : topologicalKrullDim (↥(∅ : Set (Pn K N))) = ⊥ :=
      Order.krullDim_eq_bot_iff.2 ⟨fun t => (IsEmpty.false t.2.1.nonempty.some)⟩
    rw [this] at hZ
    simp at hZ
  have hJℓ1 : J ⊔ Ideal.span {ℓ} ≠ ⊤ := by
    intro h
    rw [h] at hZne
    obtain ⟨x, hx⟩ := hZne
    have h1 : (1 : S K N) ∈ x.asHomogeneousIdeal.toIdeal := hx (Submodule.mem_top (x := (1 : S K N)))
    exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hdimJℓ : ringKrullDim (S K N ⧸ (J ⊔ Ideal.span {ℓ})) = m := by
    rw [← dim_projZeroLocus_add_one _ hJℓ hZne]; exact hZ
  have he : ringKrullDim (coneRing K N J ⧸
      Ideal.span {Ideal.Quotient.mk (J.map (toShat K N)) (toShat K N ℓ)}) = (m : ℕ) := by
    rw [ringKrullDim_eq_of_ringEquiv (coneRingQuotEquiv J ℓ), coneRing_dim _ hJℓ hJℓ1, hdimJℓ]
  have hcomp : ∀ P ∈ minimalPrimes (coneRing K N J),
      ((min (c + 1) m + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (coneRing K N J ⧸ P) := fun P hP =>
    le_trans (by exact_mod_cast Nat.add_le_add_right (min_le_right _ _) 1)
      (coneRing_minimalPrimes_dim J hJ hJ1 hne m hequi P hP).ge
  have hc' : TopConnDim (PrimeSpectrum (coneRing K N J)) (c + 1) :=
    (topConnDim_coneRing_iff J hJ hJ1 c).2 hY
  have hloc := KLOS.Bertini.Hartshorne.isConnectedInDim_quotient_span_singleton
    (A := coneRing K N J) _ hf he hcomp hc'
  have h2 : TopConnDim (PrimeSpectrum (coneRing K N (J ⊔ Ideal.span {ℓ})))
      (min (c - 1) (m - 2) + 1) :=
    (TopConnDim.of_ringEquiv (coneRingQuotEquiv J ℓ) hloc).mono (by omega)
  exact (topConnDim_coneRing_iff _ hJℓ hJℓ1 _).1 h2

end KLOS.Bertini.Hartshorne.PN

end
