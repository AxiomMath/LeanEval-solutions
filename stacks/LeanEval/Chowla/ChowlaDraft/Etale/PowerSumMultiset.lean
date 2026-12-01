module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Power sums determine a multiset of nonzero complex numbers

* `ChowlaDraft.multiset_eq_of_powerSum_eq`: two multisets of nonzero complex numbers with the same
  power sums `∑ a ^ n` (`n ≥ 1`) are equal (Vandermonde argument).
* `ChowlaDraft.le_of_powerSum_eq`, `ChowlaDraft.card_le_of_powerSum_eq`: a multiset of nonzero
  numbers whose power sums agree with those of `C` is `≤ C`.
* `ChowlaDraft.trace_pow_eq_sum_roots_pow`, `ChowlaDraft.finrank_le_card_of_trace_pow_eq`:
  traces of powers of an invertible endomorphism are the power sums of the roots of its
  characteristic polynomial; hence the dimension is bounded by the cardinality of any multiset
  with the same power sums.
* `ChowlaDraft.esymmMultiset`: multiset of products over `t`-submultisets.
-/

@[expose] public section

namespace ChowlaDraft

open Module Polynomial

/-- Power sum as a sum over a finset containing the support. -/
lemma powerSum_eq_sum_count (A : Multiset ℂ) (T : Finset ℂ) (hT : A.toFinset ⊆ T) (n : ℕ) :
    (A.map (· ^ n)).sum = ∑ s ∈ T, (A.count s : ℂ) * s ^ n := by
  classical
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  exact Finset.sum_subset hT (fun s _ hs => by
    simp [Multiset.count_eq_zero.mpr (by simpa using hs)])

/-- Two multisets of nonzero complex numbers with the same power sums are equal. -/
theorem multiset_eq_of_powerSum_eq {A B : Multiset ℂ} (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B)
    (h : ∀ n ≥ 1, (A.map (· ^ n)).sum = (B.map (· ^ n)).sum) : A = B := by
  classical
  set T : Finset ℂ := (A + B).toFinset with hTdef
  have hTA : A.toFinset ⊆ T := fun x hx => by simp [hTdef] at hx ⊢; exact Or.inl hx
  have hTB : B.toFinset ⊆ T := fun x hx => by simp [hTdef] at hx ⊢; exact Or.inr hx
  let e : Fin T.card ≃ T := T.equivFin.symm
  let f : Fin T.card → ℂ := fun i => (e i : ℂ)
  have hf : Function.Injective f := fun i j hij => e.injective (Subtype.ext hij)
  let v : Fin T.card → ℂ := fun i => ((A.count (f i) : ℂ) - (B.count (f i) : ℂ)) * f i
  have key : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro i
    have h1 := h (i + 1) (by omega)
    rw [powerSum_eq_sum_count A T hTA, powerSum_eq_sum_count B T hTB] at h1
    have h2 : ∑ s ∈ T, ((A.count s : ℂ) - B.count s) * s * s ^ (i : ℕ) = 0 := by
      have := sub_eq_zero.mpr h1
      rw [← this, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [← Finset.sum_coe_sort T] at h2
    rw [← h2]
    exact Fintype.sum_equiv e _ _ (fun j => rfl)
  ext s
  by_cases hs : s ∈ T
  · obtain ⟨j, hj⟩ : ∃ j, f j = s := ⟨e.symm ⟨s, hs⟩, by simp [f]⟩
    have := congrFun key j
    simp only [v, Pi.zero_apply, hj, mul_eq_zero] at this
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp only [hTdef, Multiset.mem_toFinset, Multiset.mem_add] at hs
      tauto
    rcases this with h0 | h0
    · exact_mod_cast sub_eq_zero.mp h0
    · exact absurd h0 hs0
  · have a1 : A.count s = 0 := Multiset.count_eq_zero.mpr (fun hh => hs (by simp [hTdef, hh]))
    have a2 : B.count s = 0 := Multiset.count_eq_zero.mpr (fun hh => hs (by simp [hTdef, hh]))
    rw [a1, a2]

/-- If the power sums of `A` (no zeros) agree with those of `C`, then `A = C.filter (· ≠ 0)`. -/
theorem eq_filter_of_powerSum_eq {A C : Multiset ℂ} (hA : (0 : ℂ) ∉ A)
    (h : ∀ n ≥ 1, (A.map (· ^ n)).sum = (C.map (· ^ n)).sum) : A = C.filter (· ≠ 0) := by
  apply multiset_eq_of_powerSum_eq hA (by simp)
  intro n hn
  rw [h n hn]
  have : C = C.filter (· ≠ 0) + C.filter (¬ · ≠ 0) := (Multiset.filter_add_not _ _).symm
  conv_lhs => rw [this]
  rw [Multiset.map_add, Multiset.sum_add]
  have : (Multiset.map (· ^ n) (Multiset.filter (fun x => ¬ x ≠ 0) C)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    have := (Multiset.mem_filter.mp hy).2
    simp only [not_not] at this
    simp [this, zero_pow (by omega : n ≠ 0)]
  rw [this, add_zero]

/-- If the power sums of `A` (no zeros) agree with those of `C`, then `A ≤ C`. -/
theorem le_of_powerSum_eq {A C : Multiset ℂ} (hA : (0 : ℂ) ∉ A)
    (h : ∀ n ≥ 1, (A.map (· ^ n)).sum = (C.map (· ^ n)).sum) : A ≤ C := by
  rw [eq_filter_of_powerSum_eq hA h]
  exact Multiset.filter_le _ _

/-- If two multisets of complex numbers (the first with no zeros) have the same power sums `∑ aⁿ` for all `n ≥ 1`, then the first has cardinality at most that of the second. -/
theorem card_le_of_powerSum_eq {A C : Multiset ℂ} (hA : (0 : ℂ) ∉ A)
    (h : ∀ n ≥ 1, (A.map (· ^ n)).sum = (C.map (· ^ n)).sum) : Multiset.card A ≤ Multiset.card C :=
  Multiset.card_le_card (le_of_powerSum_eq hA h)

/-! ### Traces of powers over an algebraically closed field -/

section Trace

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Trace of a power of an endomorphism over `ℂ` is the power sum of the roots of the
characteristic polynomial. -/
theorem trace_pow_eq_sum_roots_pow (G : Module.End ℂ W) (n : ℕ) :
    LinearMap.trace ℂ W (G ^ n) = (G.charpoly.roots.map (· ^ n)).sum := by
  classical
  have hind := G.independent_maxGenEigenspace
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind
    (Module.End.iSup_maxGenEigenspace_eq_top G)
  have hfin : {μ | G.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have hmaps : ∀ μ, Set.MapsTo (G ^ n) ↑(G.maxGenEigenspace μ) ↑(G.maxGenEigenspace μ) :=
    fun μ => (G.mapsTo_maxGenEigenspace_of_comm (Commute.pow_right (Commute.refl G) n) μ)
  have hterm : ∀ μ, LinearMap.trace ℂ _ ((G ^ n).restrict (hmaps μ)) =
      (G.charpoly.rootMultiplicity μ : ℂ) * μ ^ n := by
    intro μ
    have hR : (G ^ n).restrict (hmaps μ) =
        (G.restrict (G.mapsTo_maxGenEigenspace_of_comm (Commute.refl G) μ)) ^ n := by
      exact (Module.End.pow_restrict n _ _).symm
    have hnil := G.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ
    set R := G.restrict (G.mapsTo_maxGenEigenspace_of_comm (Commute.refl G) μ)
    have hab : Commute R (algebraMap ℂ _ μ) := Algebra.commute_algebraMap_right μ R
    have h1 : IsNilpotent (R ^ n - algebraMap ℂ _ (μ ^ n)) := by
      have e : R ^ n - algebraMap ℂ _ (μ ^ n) = R ^ n - (algebraMap ℂ _ μ) ^ n := by simp
      rw [e, ← hab.geom_sum₂_mul n]
      refine Commute.isNilpotent_mul_left ?_ hnil
      refine Commute.sum_left _ _ _ (fun i _ => ?_)
      have c1 : Commute R (R - algebraMap ℂ _ μ) := (Commute.refl R).sub_right hab
      have c2 : Commute (algebraMap ℂ _ μ) (R - algebraMap ℂ _ μ) :=
        hab.symm.sub_right (Commute.refl _)
      exact (c1.pow_left i).mul_left (c2.pow_left _)
    have h2 := LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent (f := (1 : Module.End ℂ _))
      (g := R ^ n) (μ ^ n) (Commute.one_left _) h1
    rw [hR]
    have h3 : (1 : Module.End ℂ _) ∘ₗ (R ^ n) = R ^ n := by ext; simp
    rw [h3, LinearMap.trace_one, LinearMap.finrank_maxGenEigenspace_eq] at h2
    rw [h2]; ring
  rw [LinearMap.trace_eq_sum_trace_restrict' hds hfin hmaps]
  simp_rw [hterm]
  rw [Finset.sum_multiset_map_count]
  simp_rw [Polynomial.count_roots, nsmul_eq_mul]
  have z1 : ∀ μ, μ ∉ G.charpoly.roots.toFinset →
      (G.charpoly.rootMultiplicity μ : ℂ) * μ ^ n = 0 := by
    intro μ hμ
    have : G.charpoly.rootMultiplicity μ = 0 := by
      rw [← Polynomial.count_roots]
      exact Multiset.count_eq_zero.mpr (fun h => hμ (Multiset.mem_toFinset.mpr h))
    simp [this]
  have z2 : ∀ μ, μ ∉ hfin.toFinset → (G.charpoly.rootMultiplicity μ : ℂ) * μ ^ n = 0 := by
    intro μ hμ
    have hb : G.maxGenEigenspace μ = ⊥ := by simpa using hμ
    have : G.charpoly.rootMultiplicity μ = 0 := by
      rw [← LinearMap.finrank_maxGenEigenspace_eq, hb]; simp
    simp [this]
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := G.charpoly.roots.toFinset))
      (fun μ _ h => z2 μ h),
    Finset.sum_subset (Finset.subset_union_right (s₁ := hfin.toFinset))
      (fun μ _ h => z1 μ h)]

end Trace

/-! ### Specialisation to eigenvalues -/

section Eigenvalues

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The multiset of eigenvalues (in `ℂ`, via `ι`) of an endomorphism, with algebraic multiplicity. -/
noncomputable def eigenMultiset (ι : K →+* ℂ) (F : Module.End K V) : Multiset ℂ :=
  ((LinearMap.charpoly F).map ι).roots

/-- The number of eigenvalues, counted with algebraic multiplicity, is the dimension of the space. -/
lemma card_eigenMultiset (ι : K →+* ℂ) (F : Module.End K V) :
    Multiset.card (eigenMultiset ι F) = finrank K V := by
  unfold eigenMultiset
  rw [IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_map, LinearMap.charpoly_natDegree]

/-- The trace of `F ^ n` is the `n`-th power sum of the eigenvalue multiset. -/
theorem trace_pow_eq_sum_eigenMultiset (ι : K →+* ℂ) (F : Module.End K V) (n : ℕ) :
    ι (LinearMap.trace K V (F ^ n)) = ((eigenMultiset ι F).map (· ^ n)).sum := by
  classical
  let b := Module.finBasis K V
  set M := LinearMap.toMatrix b b F with hM
  let G : Module.End ℂ (Fin (finrank K V) → ℂ) := Matrix.toLin' (M.map ι)
  have h1 : LinearMap.trace K V (F ^ n) = (M ^ n).trace := by
    rw [LinearMap.trace_eq_matrix_trace K b]
    exact congrArg Matrix.trace (map_pow (LinearMap.toMatrixAlgEquiv b) F n)
  have h2 : G.charpoly = (LinearMap.charpoly F).map ι := by
    rw [← LinearMap.charpoly_toMatrix F b, ← hM, ← Matrix.charpoly_map]
    exact Matrix.charpoly_toLin' _
  have h3 := trace_pow_eq_sum_roots_pow G n
  rw [h2] at h3
  unfold eigenMultiset
  rw [← h3]
  have h4 : G ^ n = Matrix.toLin' ((M.map ι) ^ n) :=
    (map_pow (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin (finrank K V))) (M.map ι) n).symm
  rw [h4, Matrix.trace_toLin'_eq, h1]
  have h5 : (M.map ι) ^ n = (M ^ n).map ι := (map_pow ι.mapMatrix M n).symm
  rw [h5]
  simp [Matrix.trace, map_sum]

/-- For an invertible endomorphism, `0` is not an eigenvalue. -/
theorem zero_notMem_eigenMultiset (ι : K →+* ℂ) {F : Module.End K V} (hF : IsUnit F) :
    (0 : ℂ) ∉ eigenMultiset ι F := by
  unfold eigenMultiset
  intro h
  have hne : (LinearMap.charpoly F).map ι ≠ 0 :=
    (Polynomial.Monic.map ι (LinearMap.charpoly_monic F)).ne_zero
  have h0 := (Polynomial.mem_roots hne).mp h
  rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
    map_eq_zero] at h0
  have hd : IsUnit (LinearMap.det F) := hF.map (LinearMap.det : Module.End K V →* K)
  rw [LinearMap.det_eq_sign_charpoly_coeff, h0, mul_zero] at hd
  exact not_isUnit_zero hd

/-- If `∀ n ≥ 1`, `tr (F ^ n)` is the `n`-th power sum of `C`, with `F` invertible, then
`finrank K V ≤ card C`. -/
theorem finrank_le_card_of_trace_pow_eq (ι : K →+* ℂ) {F : Module.End K V} (hF : IsUnit F)
    (C : Multiset ℂ)
    (h : ∀ n ≥ 1, ι (LinearMap.trace K V (F ^ n)) = (C.map (· ^ n)).sum) :
    finrank K V ≤ Multiset.card C := by
  rw [← card_eigenMultiset ι F]
  exact card_le_of_powerSum_eq (zero_notMem_eigenMultiset ι hF) (fun n hn => by
    rw [← trace_pow_eq_sum_eigenMultiset, h n hn])

end Eigenvalues

/-! ### Elementary symmetric multisets -/

/-- The multiset of products over the `t`-element submultisets of `α`. -/
def esymmMultiset {R : Type*} [CommSemiring R] (α : Multiset R) (t : ℕ) : Multiset R :=
  (α.powersetCard t).map Multiset.prod

/-- The multiset `esymmMultiset α t` of `t`-fold products has `(card α).choose t` elements. -/
theorem esymmMultiset_card {R : Type*} [CommSemiring R] (α : Multiset R) (t : ℕ) :
    Multiset.card (esymmMultiset α t) = (Multiset.card α).choose t := by
  simp [esymmMultiset]

/-- The `n`-th power sum of the `t`-fold products of `α` is the `t`-th elementary symmetric function of the `n`-th powers of `α`. -/
theorem esymmMultiset_powerSum {R : Type*} [CommSemiring R] (α : Multiset R) (t n : ℕ) :
    ((esymmMultiset α t).map (· ^ n)).sum = Multiset.esymm (α.map (· ^ n)) t := by
  unfold esymmMultiset Multiset.esymm
  rw [Multiset.map_map, Multiset.powersetCard_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro s _
  simp [Multiset.prod_map_pow]


end ChowlaDraft
