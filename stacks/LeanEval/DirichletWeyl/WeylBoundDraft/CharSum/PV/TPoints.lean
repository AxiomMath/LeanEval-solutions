module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.Setup
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.PointSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.LiftedSum
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.StratificationLFunction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPointDegree

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Points of `T' = 𝔸¹ ∖ {0,1}` over finite fields, grouped by closed points

`tEvalEquiv`: `𝔽_p`-algebra maps `𝔽_p[r][1/(r(r-1))] → K` are the points `r ∈ K ∖ {0,1}`;
`tPt r` is the closed point of `T'` below `r ∈ 𝔽_{p^n} ∖ {0,1}`; `natCard_tPt_fibre` counts the fibre
(model: `Sheaf/PointSum.lean`, `CurveSheaf/PointSum.lean` `kerPt`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.Sheaf

variable {p : ℕ} [Fact p.Prime]

section AlgHom

variable (K : Type*) [Field K] [Algebra (ZMod p) K]

/-- `𝔽_p`-algebra maps `𝔽_p[r][1/(r(r-1))] → K` are the points `r ∈ K` with `r (r-1) ≠ 0`. -/
def tEvalEquiv : (tRing p →ₐ[ZMod p] K) ≃ {r : K // r * (r - 1) ≠ 0} where
  toFun φ := ⟨φ (algebraMap (Polynomial (ZMod p)) (tRing p) Polynomial.X), by
    have hu : IsUnit (algebraMap (Polynomial (ZMod p)) (tRing p)
        ((Polynomial.X : Polynomial (ZMod p)) * (Polynomial.X - 1))) :=
      IsLocalization.Away.algebraMap_isUnit _
    have := (hu.map φ).ne_zero
    convert this using 1
    simp⟩
  invFun r :=
    IsLocalization.liftAlgHom (M := Submonoid.powers ((Polynomial.X : Polynomial (ZMod p)) *
      (Polynomial.X - 1))) (S := tRing p) (f := Polynomial.aeval r.1) (by
        rintro ⟨_, n, rfl⟩
        simp only [map_pow]
        have : Polynomial.aeval (R := ZMod p) r.1 ((Polynomial.X : Polynomial (ZMod p)) *
            (Polynomial.X - 1)) = r.1 * (r.1 - 1) := by simp
        rw [this]
        exact (isUnit_iff_ne_zero.2 r.2).pow n)
  left_inv φ := by
    apply IsLocalization.algHom_ext (Submonoid.powers ((Polynomial.X : Polynomial (ZMod p)) *
      (Polynomial.X - 1)))
    apply Polynomial.algHom_ext
    exact (IsLocalization.lift_eq _ _).trans (by simp; rfl)
  right_inv r := by
    apply Subtype.ext
    simp

end AlgHom

variable (p) in
/-- The structure morphism `T' ⟶ Spec 𝔽_p`. -/
def tStructure : tScheme p ⟶ Spec (.of (ZMod p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (tRing p)))

instance : LocallyOfFiniteType (tStructure p) := by
  rw [tStructure, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

/-- The residue degree of a closed point of `T'` is the `𝔽_p`-dimension of the quotient of the
coordinate ring by the maximal ideal. -/
theorem residueDegree_tStructure_eq_finrank_quotient (y : closedPoints (tScheme p)) :
    Stacks.EtaleCohomology.residueDegree (tStructure p) y.1 =
      Module.finrank (ZMod p) (tRing p ⧸ PrimeSpectrum.asIdeal y.1) := by
  have hmax : (PrimeSpectrum.asIdeal y.1).IsMaximal :=
    PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 y.2
  let eL := Stacks.Chow.quotientEquivResidueFieldSpec (CommRingCat.of (tRing p)) y.1
  letI : Algebra (ZMod p) ((tScheme p).residueField y.1) :=
    (fieldToResidue (tStructure p) y.1).hom.toAlgebra
  symm
  exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl (ZMod p)) eL (RingHom.ext_zmod _ _)

section Fibre

variable {n : ℕ}

theorem ker_tAlgHom_isMaximal (φ : tRing p →ₐ[ZMod p] GaloisField p n) :
    (RingHom.ker (φ : tRing p →+* GaloisField p n)).IsMaximal := by
  have hinj : Function.Injective (RingHom.kerLift (φ : tRing p →+* GaloisField p n)) :=
    RingHom.kerLift_injective _
  haveI : IsDomain (tRing p ⧸ RingHom.ker (φ : tRing p →+* GaloisField p n)) :=
    hinj.isDomain _
  haveI : Finite (tRing p ⧸ RingHom.ker (φ : tRing p →+* GaloisField p n)) :=
    Finite.of_injective _ hinj
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

/-- The closed point of `T'` below `φ : 𝔽_p[r][1/(r(r-1))] → 𝔽_{p^n}` (the kernel of `φ`). -/
def tKerPt (φ : tRing p →ₐ[ZMod p] GaloisField p n) : closedPoints (tScheme p) :=
  ⟨⟨RingHom.ker (φ : tRing p →+* GaloisField p n), RingHom.ker_isPrime _⟩,
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 (ker_tAlgHom_isMaximal φ)⟩

/-- The fibre of `tKerPt` over `y` is the set of `𝔽_p`-embeddings `A/𝔪_y → 𝔽_{p^n}`. -/
def tKerPtFibreEquiv (y : closedPoints (tScheme p)) :
    {φ : tRing p →ₐ[ZMod p] GaloisField p n // tKerPt φ = y} ≃
      ((tRing p ⧸ PrimeSpectrum.asIdeal y.1) →ₐ[ZMod p] GaloisField p n) := by
  have hmax : (PrimeSpectrum.asIdeal y.1).IsMaximal :=
    PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 y.2
  letI : Field (tRing p ⧸ PrimeSpectrum.asIdeal y.1) :=
    Ideal.Quotient.field (PrimeSpectrum.asIdeal y.1)
  have hker : ∀ φ : tRing p →ₐ[ZMod p] GaloisField p n,
      tKerPt φ = y → RingHom.ker (φ : tRing p →+* GaloisField p n) =
        PrimeSpectrum.asIdeal y.1 := fun φ h => by
    have := congrArg (fun z : closedPoints (tScheme p) => PrimeSpectrum.asIdeal z.1) h
    exact this
  exact
  { toFun := fun φ => Ideal.Quotient.liftₐ _ φ.1 (fun a ha => by
      rw [← hker φ.1 φ.2] at ha
      exact ha)
    invFun := fun ψ => ⟨ψ.comp (Ideal.Quotient.mkₐ (ZMod p) _), by
      apply Subtype.ext
      apply PrimeSpectrum.ext
      show RingHom.ker _ = _
      ext a
      rw [RingHom.mem_ker]
      show ψ (Ideal.Quotient.mk _ a) = 0 ↔ _
      rw [map_eq_zero_iff ψ ψ.injective, Ideal.Quotient.eq_zero_iff_mem]⟩
    left_inv := fun φ => Subtype.ext (Ideal.Quotient.liftₐ_comp _ _ _)
    right_inv := fun ψ => Ideal.Quotient.algHom_ext _ (Ideal.Quotient.liftₐ_comp _ _ _) }

theorem natCard_tKerPt_fibre [NeZero n] (y : closedPoints (tScheme p)) :
    Nat.card {φ : tRing p →ₐ[ZMod p] GaloisField p n // tKerPt φ = y} =
      if Stacks.EtaleCohomology.residueDegree (tStructure p) y.1 ∣ n then
        Stacks.EtaleCohomology.residueDegree (tStructure p) y.1 else 0 := by
  have hmax : (PrimeSpectrum.asIdeal y.1).IsMaximal :=
    PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 y.2
  letI : Field (tRing p ⧸ PrimeSpectrum.asIdeal y.1) :=
    Ideal.Quotient.field (PrimeSpectrum.asIdeal y.1)
  have hK : Module.finrank (ZMod p) (GaloisField p n) = n := GaloisField.finrank p (NeZero.ne n)
  rw [Nat.card_congr (tKerPtFibreEquiv y), residueDegree_tStructure_eq_finrank_quotient]
  split_ifs with h
  · exact FiniteField.natCard_algHom_of_finrank_dvd (by rw [hK]; exact h)
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun φ => h (hK ▸ FiniteField.nonempty_algHom_iff_finrank_dvd.1 ⟨φ⟩)⟩

/-- The closed point of `T'` below `r ∈ 𝔽_{p^n} ∖ {0,1}`. -/
def tPt (r : GaloisField p n) (hr : r * (r - 1) ≠ 0) : closedPoints (tScheme p) :=
  tKerPt ((tEvalEquiv (p := p) (GaloisField p n)).symm ⟨r, hr⟩)

/-- Points of `𝔽_{p^n} ∖ {0,1}` lying over the closed point `z` of `T'` correspond to `𝔽_p`-embeddings
of the residue field. -/
def tFibreEquiv (z : closedPoints (tScheme p)) :
    {r : GaloisField p n // ∃ hr : r * (r - 1) ≠ 0, tPt r hr = z} ≃
      {φ : tRing p →ₐ[ZMod p] GaloisField p n // tKerPt φ = z} where
  toFun r := ⟨(tEvalEquiv (p := p) (GaloisField p n)).symm ⟨r.1, r.2.choose⟩, r.2.choose_spec⟩
  invFun φ := ⟨(tEvalEquiv (p := p) (GaloisField p n) φ.1).1, (tEvalEquiv (p := p) (GaloisField p n) φ.1).2, by
    have h : (tEvalEquiv (p := p) (GaloisField p n)).symm
        ⟨(tEvalEquiv (p := p) (GaloisField p n) φ.1).1, (tEvalEquiv (p := p) (GaloisField p n) φ.1).2⟩ = φ.1 := by
      simp
    unfold tPt
    rw [h]
    exact φ.2⟩
  left_inv r := by apply Subtype.ext; simp
  right_inv φ := by apply Subtype.ext; simp

/-- The finset of points of `𝔽_{p^n} ∖ {0,1}` lying over `z`. -/
def tFibre (z : closedPoints (tScheme p)) : Finset (GaloisField p n) :=
  open scoped Classical in
  Finset.univ.filter (fun r => ∃ hr : r * (r - 1) ≠ 0, tPt r hr = z)

theorem card_tFibre [NeZero n] (z : closedPoints (tScheme p)) :
    (tFibre (n := n) z).card =
      if Stacks.EtaleCohomology.residueDegree (tStructure p) z.1 ∣ n then
        Stacks.EtaleCohomology.residueDegree (tStructure p) z.1 else 0 := by
  classical
  rw [← natCard_tKerPt_fibre z, ← Nat.card_congr (tFibreEquiv z), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  rfl

/-- Every closed point `w` of `T'` has a point `x ∈ 𝔽_{p^{deg w}} ∖ {0,1}` lying over it. -/
theorem exists_tPt_eq_residueDegree (w : closedPoints (tScheme p)) :
    ∃ (hn : 1 ≤ Stacks.EtaleCohomology.residueDegree (tStructure p) w.1)
      (x : GaloisField p (Stacks.EtaleCohomology.residueDegree (tStructure p) w.1))
      (hx : x * (x - 1) ≠ 0), tPt x hx = w := by
  classical
  set n := Stacks.EtaleCohomology.residueDegree (tStructure p) w.1 with hn
  have hn0 : n ≠ 0 := by
    rw [hn, residueDegree_tStructure_eq_finrank_quotient]
    have hmax : (PrimeSpectrum.asIdeal w.1).IsMaximal :=
      PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 w.2
    letI : Field (tRing p ⧸ PrimeSpectrum.asIdeal w.1) := Ideal.Quotient.field _
    haveI : Module.Finite (ZMod p) (tRing p ⧸ PrimeSpectrum.asIdeal w.1) := by
      haveI : Finite (tRing p ⧸ PrimeSpectrum.asIdeal w.1) := by
        have e := Stacks.Chow.quotientEquivResidueFieldSpec (CommRingCat.of (tRing p)) w.1
        haveI : Finite ((tScheme p).residueField w.1) :=
          finite_residueField (tStructure p) w.1 w.2
        exact Finite.of_equiv _ e.symm.toEquiv
      exact Module.Finite.of_finite
    exact (Module.finrank_pos).ne'
  haveI : NeZero n := ⟨hn0⟩
  have hc := card_tFibre (n := n) w
  rw [if_pos dvd_rfl] at hc
  have : (tFibre (n := n) w).Nonempty := by
    rw [← Finset.card_pos, hc]; exact Nat.pos_of_ne_zero hn0
  obtain ⟨x, hx⟩ := this
  obtain ⟨hx', hxw⟩ := (Finset.mem_filter.1 hx).2
  exact ⟨Nat.one_le_iff_ne_zero.2 hn0, x, hx', hxw⟩

/-- The closed point below `σ r` equals the one below `r`, for a field embedding `σ`. -/
theorem tPt_map {m : ℕ} (σ : GaloisField p n →+* GaloisField p m) (r : GaloisField p n)
    (hr : r * (r - 1) ≠ 0) (hσ : σ r * (σ r - 1) ≠ 0) : tPt (σ r) hσ = tPt r hr := by
  have hcomm : σ.comp (algebraMap (ZMod p) (GaloisField p n)) =
      algebraMap (ZMod p) (GaloisField p m) := RingHom.ext_zmod _ _
  let σa : GaloisField p n →ₐ[ZMod p] GaloisField p m :=
    { σ with commutes' := fun c => DFunLike.congr_fun hcomm c }
  have key : (tEvalEquiv (p := p) (GaloisField p m)).symm ⟨σ r, hσ⟩ =
      σa.comp ((tEvalEquiv (p := p) (GaloisField p n)).symm ⟨r, hr⟩) := by
    apply (tEvalEquiv (p := p) (GaloisField p m)).injective
    apply Subtype.ext
    simp [tEvalEquiv, σa]
  unfold tPt tKerPt
  rw [key]
  apply Subtype.ext
  apply PrimeSpectrum.ext
  show RingHom.ker _ = RingHom.ker _
  ext a
  simp only [RingHom.mem_ker]
  show σ _ = 0 ↔ _
  rw [map_eq_zero_iff σ σ.injective]

end Fibre

section Regroup

variable {V : Scheme.{0}} (j : V ⟶ tScheme p) [IsOpenImmersion j]

instance : IsJacobsonRing (tRing p) := isJacobsonRing_of_finiteType (A := ZMod p)

instance : JacobsonSpace (tScheme p) :=
  inferInstanceAs (JacobsonSpace (PrimeSpectrum (tRing p)))

/-- The image of a closed point of an open subscheme of `T'` is a closed point of `T'`. -/
theorem isClosed_open_pt (y : closedPoints V) : IsClosed ({j.base y.1} : Set (tScheme p)) := by
  have h : y.1 ∈ j.base ⁻¹' closedPoints (tScheme p) := by
    rw [j.isOpenEmbedding.preimage_closedPoints]; exact y.2
  exact h

/-- A point of `V` mapping to a closed point of `T'` is closed. -/
theorem mem_closedPoints_of_map {v : V} (h : IsClosed ({j.base v} : Set (tScheme p))) :
    v ∈ closedPoints V := by
  have : v ∈ j.base ⁻¹' closedPoints (tScheme p) := h
  rwa [j.isOpenEmbedding.preimage_closedPoints] at this

/-- The closed point of `T'` below a closed point of an open subscheme. -/
def openPt (y : closedPoints V) : closedPoints (tScheme p) := ⟨j.base y.1, isClosed_open_pt j y⟩

theorem residueDegree_open_pt (y : closedPoints V) :
    Stacks.EtaleCohomology.residueDegree (j ≫ tStructure p) y.1 =
      Stacks.EtaleCohomology.residueDegree (tStructure p) (openPt j y).1 :=
  Stacks.EtaleCohomology.residueDegree_comp_of_bijective j (tStructure p) y.1
    (ConcreteCategory.bijective_of_isIso _)

open scoped Classical in
/-- **Regrouping**: for `V ⊆ T'` open with finite complement of closed points, there is `D` such
that for every `n ≥ 1` the point sum `Σ_{y ∈ V closed, deg y ∣ n} deg y · a y` equals a sum `Σ_{r ∈ S} b r`
over a subset `S ⊆ 𝔽_{p^n} ∖ {0,1}` missing at most `D` points, whenever `a y = b r` for `r ∈ S` over `y`. -/
theorem tPoints_regroup
    (hfin : {z : closedPoints (tScheme p) | z.1 ∉ Set.range j.base}.Finite) :
    ∃ D : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ S : Finset (GaloisField p n),
      S ⊆ Finset.univ.filter (fun r : GaloisField p n => r ≠ 0 ∧ r ≠ 1) ∧
      (Finset.univ.filter (fun r : GaloisField p n => r ≠ 0 ∧ r ≠ 1) \ S).card ≤ D ∧
      ∀ (a : closedPoints V → ℝ) (b : GaloisField p n → ℝ),
        (∀ (y : closedPoints V) (r : GaloisField p n) (hr : r * (r - 1) ≠ 0), r ∈ S →
          (tPt r hr).1 = j.base y.1 →
          Stacks.EtaleCohomology.residueDegree (j ≫ tStructure p) y.1 ∣ n → a y = b r) →
        ∑ᶠ (y : closedPoints V) (_ : Stacks.EtaleCohomology.residueDegree (j ≫ tStructure p) y.1 ∣ n),
            (Stacks.EtaleCohomology.residueDegree (j ≫ tStructure p) y.1 : ℝ) * a y =
          ∑ r ∈ S, b r := by
  refine ⟨∑ z ∈ hfin.toFinset, Stacks.EtaleCohomology.residueDegree (tStructure p) z.1, fun n hn => ?_⟩
  haveI : NeZero n := ⟨by omega⟩
  -- the points of `𝔽_{p^n} ∖ {0,1}` lying over a point of `V`
  let Rel : GaloisField p n → closedPoints V → Prop := fun r y =>
    ∃ hr : r * (r - 1) ≠ 0, (tPt r hr).1 = j.base y.1
  let S : Finset (GaloisField p n) := Finset.univ.filter (fun r =>
    ∃ hr : r * (r - 1) ≠ 0, (tPt r hr).1 ∈ Set.range j.base)
  have hRelinj : ∀ r y y', Rel r y → Rel r y' → y = y' := by
    rintro r y y' ⟨h1, e1⟩ ⟨h2, e2⟩
    exact Subtype.ext (j.isOpenEmbedding.injective (e1.symm.trans e2))
  have hfibre : ∀ y : closedPoints V, S.filter (fun r => Rel r y) = tFibre (openPt j y) := by
    intro y
    ext r
    constructor
    · intro h
      obtain ⟨-, hr, h2⟩ := Finset.mem_filter.1 h
      simp only [tFibre, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hr, Subtype.ext h2⟩
    · intro h
      simp only [tFibre, Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨hr, h⟩ := h
      have h' : (tPt r hr).1 = j.base y.1 := congrArg Subtype.val h
      refine Finset.mem_filter.2 ⟨?_, hr, h'⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hr, y.1, h'.symm⟩
  refine ⟨S, ?_, ?_, ?_⟩
  · intro r hr
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨h, -⟩ := hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨left_ne_zero_of_mul h, fun h1 => by simp [h1] at h⟩
  · have hsub : Finset.univ.filter (fun r : GaloisField p n => r ≠ 0 ∧ r ≠ 1) \ S ⊆
        hfin.toFinset.biUnion (fun z => tFibre z) := by
      intro r hr
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, S, not_exists] at hr
      obtain ⟨⟨h0, h1⟩, hn⟩ := hr
      have hr' : r * (r - 1) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.2 h1)
      simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      refine ⟨tPt r hr', hn hr', ?_⟩
      simp only [tFibre, Finset.mem_filter, Finset.mem_univ, true_and]
      first | exact ⟨hr', rfl⟩ | exact ⟨hr', trivial⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun z _ => ?_
    rw [card_tFibre]
    split_ifs <;> simp
  · intro a b hab
    -- existence of the point of `V` below `r ∈ S`
    have hex : ∀ r ∈ S, ∃ y : closedPoints V, Rel r y := by
      intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨hr', v, hv⟩ := hr
      have hcl : IsClosed ({j.base v} : Set (tScheme p)) := by rw [hv]; exact (tPt r hr').2
      exact ⟨⟨v, mem_closedPoints_of_map j hcl⟩, hr', hv.symm⟩
    have hcard : ∀ y : closedPoints V, (S.filter (fun r => Rel r y)).card =
        if Stacks.EtaleCohomology.residueDegree (j ≫ tStructure p) y.1 ∣ n then
          Stacks.EtaleCohomology.residueDegree (j ≫ tStructure p) y.1 else 0 := by
      intro y
      rw [hfibre, card_tFibre, residueDegree_open_pt]
    have hdvd : ∀ r ∈ S, ∀ y, Rel r y →
        Stacks.EtaleCohomology.residueDegree (j ≫ tStructure p) y.1 ∣ n := by
      intro r hr y hy
      by_contra hnd
      have h0 := hcard y
      rw [if_neg hnd, Finset.card_eq_zero] at h0
      have : r ∈ S.filter (fun r => Rel r y) := Finset.mem_filter.2 ⟨hr, hy⟩
      rw [h0] at this
      simp at this
    set Yset : Set (closedPoints V) :=
      {y | Stacks.EtaleCohomology.residueDegree (j ≫ tStructure p) y.1 ∣ n} with hYset
    have hYS : ∀ y : closedPoints V, y ∈ Yset → ∃ r ∈ S, Rel r y := by
      intro y hy
      have hy2 : Stacks.EtaleCohomology.residueDegree (j ≫ tStructure p) y.1 ∣ n := hy
      have hc := hcard y
      rw [if_pos hy2] at hc
      have hpos : 0 < Stacks.EtaleCohomology.residueDegree (tStructure p) (openPt j y).1 :=
        Stacks.EtaleCohomology.residueDegree_pos (tStructure p) _ (openPt j y).2
      rw [← residueDegree_open_pt] at hpos
      have : (S.filter (fun r => Rel r y)).Nonempty := by
        rw [← Finset.card_pos, hc]; exact hpos
      obtain ⟨r, hr⟩ := this
      exact ⟨r, (Finset.mem_filter.1 hr).1, (Finset.mem_filter.1 hr).2⟩
    have hYfin : Yset.Finite := by
      choose! g hgS hgRel using hYS
      refine Set.Finite.of_injOn (f := g) (t := (S : Set (GaloisField p n))) (fun y hy => hgS y hy) ?_
        S.finite_toSet
      intro y hy y' hy' h
      refine hRelinj (g y) y y' (hgRel y hy) ?_
      rw [h]; exact hgRel y' hy'
    have hL : ∑ᶠ (y : closedPoints V)
        (_ : Stacks.EtaleCohomology.residueDegree (j ≫ tStructure p) y.1 ∣ n),
        (Stacks.EtaleCohomology.residueDegree (j ≫ tStructure p) y.1 : ℝ) * a y =
        ∑ y ∈ hYfin.toFinset,
          (Stacks.EtaleCohomology.residueDegree (j ≫ tStructure p) y.1 : ℝ) * a y :=
      finsum_mem_eq_finite_toFinset_sum (fun y : closedPoints V =>
        (Stacks.EtaleCohomology.residueDegree (j ≫ tStructure p) y.1 : ℝ) * a y) hYfin
    rw [hL]
    calc ∑ y ∈ hYfin.toFinset,
          (Stacks.EtaleCohomology.residueDegree (j ≫ tStructure p) y.1 : ℝ) * a y
        = ∑ y ∈ hYfin.toFinset, ∑ r ∈ S, if Rel r y then b r else 0 := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hy' : y ∈ Yset := hYfin.mem_toFinset.1 hy
          have hy2 : Stacks.EtaleCohomology.residueDegree (j ≫ tStructure p) y.1 ∣ n := hy'
          rw [← Finset.sum_filter]
          have h1 : ∀ r ∈ S.filter (fun r => Rel r y), b r = a y := by
            intro r hr
            obtain ⟨hrS, hrel⟩ := Finset.mem_filter.1 hr
            obtain ⟨hr0, h2⟩ := hrel
            exact (hab y r hr0 hrS h2 hy').symm
          rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard y, if_pos hy2, nsmul_eq_mul]
      _ = ∑ r ∈ S, ∑ y ∈ hYfin.toFinset, if Rel r y then b r else 0 := Finset.sum_comm
      _ = ∑ r ∈ S, b r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          obtain ⟨y0, h0⟩ := hex r hr
          have hy0 : y0 ∈ hYfin.toFinset := hYfin.mem_toFinset.2 (hdvd r hr y0 h0)
          rw [Finset.sum_eq_single y0]
          · simp [h0]
          · intro y _ hne
            rw [if_neg]
            exact fun h => hne (hRelinj r y y0 h h0)
          · intro h; exact absurd hy0 h

end Regroup

end DirichletWeylBound.CharSum.Sheaf
