module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S3Proofs.Alg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S3Proofs.Stab
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S3Proofs.Closed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Glue.SplitScheme

set_option maxSynthPendingDepth 3

/-!
# S3, scheme part
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.S893.S3

open KLOS

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    [IsIntegral X] [Nontrivial X] {ι : Type u} [Finite ι] (Y : ι → Scheme.{u}) [∀ i, IsIntegral (Y i)]
    (π : ∀ i, Y i ⟶ X) [∀ i, LocallyQuasiFinite (π i)] [∀ i, QuasiCompact (π i)]

/-- **L1**: a common affine open over which all `πᵢ` are finite étale.  From
`Split.exists_affine_finite_etale` for each `i`, shrinking to a basic open (finite étale is stable
under base change to `D(g) ⊆ U`; `HasRingHomProperty.appLE`). -/
theorem exists_common_affine {fX : X ⟶ Spec (.of k)} [LocallyOfFiniteType fX]
    (fY : ∀ i, Y i ⟶ Spec (.of k)) [∀ i, LocallyOfFiniteType (fY i)]
    (hπ : ∀ i, π i ≫ fX = fY i)
    (hdom : ∀ i, π i (genericPoint (Y i)) = genericPoint X)
    (V : X.Opens) (hV : (V : Set X).Nonempty) :
    ∃ U : X.Opens, U ≤ V ∧ (U : Set X).Nonempty ∧ IsAffineOpen U ∧
      ∀ i, IsAffineOpen (π i ⁻¹ᵁ U) ∧ (π i |>.appLE U (π i ⁻¹ᵁ U) le_rfl).hom.Finite ∧
        (π i |>.appLE U (π i ⁻¹ᵁ U) le_rfl).hom.Etale := by
  haveI := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, ∃ U : X.Opens, U ≤ V ∧ (U : Set X).Nonempty ∧ IsAffineOpen U ∧
      ∀ i ∈ s, IsAffineOpen (π i ⁻¹ᵁ U) ∧ (π i |>.appLE U (π i ⁻¹ᵁ U) le_rfl).hom.Finite ∧
        (π i |>.appLE U (π i ⁻¹ᵁ U) le_rfl).hom.Etale by
    obtain ⟨U, h1, h2, h3, h4⟩ := H Finset.univ
    exact ⟨U, h1, h2, h3, fun i => h4 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
    exact ⟨U, hUV, ⟨x, hxU⟩, hU, by simp⟩
  | insert j s hj IH =>
    obtain ⟨U, hUV, hUne, hU, hall⟩ := IH
    obtain ⟨U', hU'U, hU'ne, hU', hUj, hfin, het⟩ :=
      Split.exists_affine_finite_etale (hπ j) (hdom j) U hUne
    refine ⟨U', hU'U.trans hUV, hU'ne, hU', ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | his
    · exact ⟨hUj, hfin, het⟩
    · obtain ⟨h1, h2, h3⟩ := hall i his
      exact shrink_fe (π i) U hU h1 h2 h3 U' hU' hU'U

/-- **L2b** (the genuinely scheme-theoretic leaf; cf. `Split.split_of_isSplitAlg`, of which this is
the version in which the point is the one corresponding to `m`): if the fibre algebra of the
finite `A = Γ(X,U) → B = Γ(π⁻¹U)` over the maximal ideal `m` is `n` copies of `A/m`, then `π` is
completely split at the point `t = hU.fromSpec m`.  Proof: a point `c` over `t` is a prime `q` of
`B` over `m`; `𝒪_{X,t} = A_m`, `𝒪_{Y,c} = B_q` (`IsAffineOpen.isLocalization_stalk`), and
`B/mB ≅ (A/m)ⁿ` gives `A/m ≅ B_q/qB_q` and `m B_q = q B_q`. -/
theorem isCompletelySplitAt_of_isSplitAlg_at {Y X : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : Y ⟶ X) [LocallyQuasiFinite π] [QuasiCompact π]
    (U : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (π ⁻¹ᵁ U))
    (hfin : (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.Finite) (m : Ideal Γ(X, U)) [hm : m.IsMaximal]
    (n : ℕ) (hs : IsSplitAlg (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom m n) :
    IsCompletelySplitAt π (hU.fromSpec ⟨m, hm.isPrime⟩) := by
  intro c hc
  have ht : hU.fromSpec ⟨m, hm.isPrime⟩ ∈ U := by
    have : hU.fromSpec ⟨m, hm.isPrime⟩ ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
    rwa [hU.range_fromSpec] at this
  have hx : π c ∈ U := by rw [hc]; exact ht
  have hsub : (⟨π c, hx⟩ : U) = ⟨hU.fromSpec ⟨m, hm.isPrime⟩, ht⟩ := Subtype.ext hc
  have key : (hU.primeIdealOf ⟨π c, hx⟩).asIdeal = m := by
    rw [hsub, KLOS.Split.Glue.primeIdealOf_fromSpec hU ⟨m, hm.isPrime⟩ ht]
  haveI : (hU.primeIdealOf ⟨π c, hx⟩).asIdeal.IsMaximal := key ▸ hm
  have hs' : IsSplitAlg (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom
      (hU.primeIdealOf ⟨π c, hx⟩).asIdeal n := by rw [key]; exact hs
  exact KLOS.Split.Glue.split_at_point π hU hV c hx n hs'

/-- **L2**: strengthening of `Split.split_of_isSplitAlg` in which the point `t` is the one
corresponding to `m` (so that it is the same for all covers).  (`LocallyOfFiniteType fX` is needed
so that the closed point `m` of the open `U` is closed in `X`: Jacobson.) -/
theorem split_of_isSplitAlg_at {k : Type u} [Field k] {Y X : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (fX : X ⟶ Spec (.of k)) [LocallyOfFiniteType fX] (π : Y ⟶ X)
    [LocallyQuasiFinite π] [QuasiCompact π]
    (U : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (π ⁻¹ᵁ U))
    (hfin : (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.Finite) (m : Ideal Γ(X, U)) [hm : m.IsMaximal]
    (n : ℕ) (hs : IsSplitAlg (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom m n) :
    IsClosed ({hU.fromSpec ⟨m, hm.isPrime⟩} : Set X) ∧
      IsCompletelySplitAt π (hU.fromSpec ⟨m, hm.isPrime⟩) :=
  ⟨isClosed_fromSpec_maximal fX U hU m,
    isCompletelySplitAt_of_isSplitAlg_at π U hU hV hfin m n hs⟩

variable {Y} in
/-- Main theorem for a nonempty index type. -/
theorem family_nonempty [Nonempty ι] {fX : X ⟶ Spec (.of k)} [LocallyOfFiniteType fX]
    (fY : ∀ i, Y i ⟶ Spec (.of k)) [∀ i, LocallyOfFiniteType (fY i)]
    (hπ : ∀ i, π i ≫ fX = fY i)
    (hdom : ∀ i, π i (genericPoint (Y i)) = genericPoint X) :
    Dense {t : X | IsClosed ({t} : Set X) ∧ ∀ i, IsCompletelySplitAt (π i) t} := by
  rw [dense_iff_inter_open]
  intro V hV hne
  obtain ⟨U, hUV, hUne, hU, hall⟩ := exists_common_affine Y π fY hπ hdom ⟨V, hV⟩ hne
  obtain ⟨_, hft, hna⟩ := Split.affine_data (hπ (Classical.arbitrary ι)) U hU hUne
  haveI : Nonempty U := hUne.to_subtype
  have hgen : genericPoint X ∈ (U : Set X) :=
    (genericPoint_spec X).mem_open_set_iff U.isOpen |>.2 (by simpa using hUne)
  letI : ∀ i, Algebra Γ(X, U) Γ(Y i, π i ⁻¹ᵁ U) := fun i =>
    (π i |>.appLE U (π i ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  have hne' : ∀ i, Nonempty (π i ⁻¹ᵁ U) := fun i =>
    ⟨⟨genericPoint (Y i), by simpa [hdom i] using hgen⟩⟩
  have hinj := fun i => Split.appLE_injective (hπ i) (hdom i) U hUne
  haveI : ∀ i, IsDomain Γ(Y i, π i ⁻¹ᵁ U) := fun i => by haveI := hne' i; infer_instance
  haveI : ∀ i, Module.Finite Γ(X, U) Γ(Y i, π i ⁻¹ᵁ U) := fun i => (hall i).2.1
  haveI : ∀ i, Algebra.Etale Γ(X, U) Γ(Y i, π i ⁻¹ᵁ U) := fun i => (hall i).2.2
  haveI : ∀ i, FaithfulSMul Γ(X, U) Γ(Y i, π i ⁻¹ᵁ U) := fun i =>
    (faithfulSMul_iff_algebraMap_injective _ _).2 (hinj i)
  obtain ⟨m, hm, -, hs⟩ := exists_family_split (fun i => Γ(Y i, π i ⁻¹ᵁ U)) hna 1 one_ne_zero
  have key := fun i => split_of_isSplitAlg_at fX (π i) U hU (hall i).1 (hall i).2.1 m
    (hs i).choose (hs i).choose_spec
  refine ⟨hU.fromSpec ⟨m, hm.isPrime⟩, ?_, (key (Classical.arbitrary ι)).1, fun i => (key i).2⟩
  have : hU.fromSpec ⟨m, hm.isPrime⟩ ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
  rw [hU.range_fromSpec] at this
  exact hUV this

end KLOS.S893.S3

end
