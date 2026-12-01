module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceLam
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueTorsion
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveFG
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueAbstract
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueSP

set_option maxSynthPendingDepth 3

/-!
# Transfer of a Shioda–Tate datum along a cover of abelian schemes

**Sub-lemma S1 of `exists_shiodaTate_datum_curve`** (`BLUEPRINT-LangNeron.md`, step 4 / leaves L4, L5).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]


section Helpers

attribute [local instance] CategoryTheory.Hom.group

theorem precomp_mul_hom {C : Type*} [Category C] [CartesianMonoidalCategory C] {X Y J : C}
    [GrpObj J] (s : X ⟶ Y) (a b : Y ⟶ J) : s ≫ (a * b) = s ≫ a * s ≫ b := by
  simp [Hom.mul_def, ← Category.assoc, CartesianMonoidalCategory.comp_lift]

theorem precomp_pow_hom {C : Type*} [Category C] [CartesianMonoidalCategory C] {X Y J : C}
    [GrpObj J] (s : X ⟶ Y) (f : Y ⟶ J) (m : ℕ) : s ≫ f ^ m = (s ≫ f) ^ m := by
  induction m with
  | zero =>
    simp only [pow_zero, Hom.one_def]
    rw [← Category.assoc]
    congr 1
    exact CartesianMonoidalCategory.toUnit_unique _ _
  | succ m ih => rw [pow_succ, pow_succ, precomp_mul_hom, ih]

/-- postcomposition with a monoid homomorphism, on sections. -/
def secMap {X Y : Over (Spec (CommRingCat.of A))} [GrpObj X] [GrpObj Y] (φ : X ⟶ Y) [IsMonHom φ] :
    (𝟙_ (Over (Spec (CommRingCat.of A))) ⟶ X) →* (𝟙_ (Over (Spec (CommRingCat.of A))) ⟶ Y) :=
  MonoidHom.mk' (fun s => s ≫ φ) fun a b => MonObj.mul_comp _ _ _

/-- Restriction of sections `J(A) → (J|_{A_g})(A_g)`. -/
def secRes (g : A) (J : Over (Spec (CommRingCat.of A))) [GrpObj J] :
    Sections J →* Sections (Jloc g J) :=
  (sectionsPullback (algebraMap A (Localization.Away g)) J).symm.toMonoidHom.comp
    (PtsAt.ofSection J (algebraMap A (Localization.Away g)))

theorem sectionsPullback_ptsToSections (g : A) (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (p : PtsAt (Jloc g J) (algebraMap (Localization.Away g) (Localization.Away g))) :
    sectionsPullback (algebraMap A (Localization.Away g)) J (ptsToSections p) = locPt g J p := by
  apply Over.OverMorphism.ext
  simp [sectionsPullback, pullbackHomEquiv, precompIsoEquiv, ptsToSections, locPt, fstLoc]
  first | rfl | simp [Over.mapPullbackAdj, locMap] | skip

theorem sectionsPullback_pow_ptsToSections (g : A) (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (z : Sections (Jloc g J)) (M : ℕ)
    (p : PtsAt (Jloc g J) (algebraMap (Localization.Away g) (Localization.Away g)))
    (h : z ^ M = ptsToSections p) :
    (sectionsPullback (algebraMap A (Localization.Away g)) J z) ^ M = locPt g J p := by
  refine Eq.trans ?_ (sectionsPullback_ptsToSections g J p)
  refine Eq.trans (map_pow (sectionsPullback (algebraMap A (Localization.Away g)) J).toMonoidHom z M).symm ?_
  exact congrArg (sectionsPullback (algebraMap A (Localization.Away g)) J) h

theorem sectionsPullback_secRes (g : A) (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (y : Sections J) : sectionsPullback (algebraMap A (Localization.Away g)) J (secRes g J y) =
      PtsAt.ofSection J (algebraMap A (Localization.Away g)) y :=
  (sectionsPullback (algebraMap A (Localization.Away g)) J).apply_symm_apply _

theorem ptsToSections_comp {X Y : Over (Spec (CommRingCat.of A))} [GrpObj X] [GrpObj Y]
    (p : PtsAt X (algebraMap A A)) (φ : X ⟶ Y) :
    ptsToSections p ≫ φ = ptsToSections (p ≫ φ) := by
  apply Over.OverMorphism.ext
  simp [ptsToSections]

theorem ofSection_sections_evalAt (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) (b : constPts B k) :
    PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k)
      (ptsToSections (evalAt (A' := A) τ (constPtsMap (Algebra.ofId k A) b))) =
    traceAt B J τ b := by
  let ρ : A →ₐ[k] TensorProduct k A k := Algebra.TensorProduct.includeLeft
  have hρ : ρ.toRingHom.comp (algebraMap A A) = baseChangeHom (k := k) (A := A) k := by
    ext x; rfl
  set p := evalAt (A' := A) τ (constPtsMap (Algebra.ofId k A) b) with hp
  have h1 := PtsAt.map_ofSection J ρ.toRingHom hρ (ptsToSections p)
  rw [ofSection_ptsToSections] at h1
  have h2 := evalAt_natural (A := A) (A' := A) (A'' := TensorProduct k A k) ρ hρ τ
    (constPtsMap (Algebra.ofId k A) b)
  rw [← hp] at h2
  rw [← h1, h2, constPtsMap_comp]
  unfold traceAt
  congr 2
  apply AlgHom.ext
  intro x
  simp [ρ, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.algebraMap_eq_smul_one]
  rw [Algebra.TensorProduct.one_def, ← TensorProduct.tmul_smul, smul_eq_mul, mul_one]

end Helpers

section CoverHelpers

/-- The subgroup `T ≤ J(A)` of sections whose image in `J(k ⊗ A)` is a trace `τ(a)`. -/
def trSub (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) [IsMonHom τ] : Subgroup (Sections J) :=
  (Glue.traceHom (Ω := k) B J τ).range.comap
    (PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k))

theorem mem_trSub (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) [IsMonHom τ] (y : Sections J) :
    y ∈ trSub J B τ ↔ ∃ a : constPts B k,
      traceAt B J τ a = PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) y :=
  Iff.rfl

theorem traceAt_mul' (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) [IsMonHom τ] (a b : constPts B k) :
    traceAt B J τ (a * b) = traceAt B J τ a * traceAt B J τ b :=
  map_mul (Glue.traceHom (Ω := k) B J τ) a b

theorem traceAt_pow' (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) [IsMonHom τ] (a : constPts B k) (n : ℕ) :
    traceAt B J τ (a ^ n) = traceAt B J τ a ^ n :=
  map_pow (Glue.traceHom (Ω := k) B J τ) a n

/-- `secRes g J` (restriction of sections to `A_g`) is bijective for an abelian scheme over a
regular domain of dimension `≤ 1`. -/
theorem secRes_bijective [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Ring.KrullDimLE 1 A] (g : A) (hg : g ≠ 0)
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] :
    Function.Bijective (secRes g J) :=
  sectionsRestrict_bijective (Submonoid.powers g)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hg) J

/-- **Torsion helper (`htor`).** If `y ^ e ∈ T` then `y ≡ g mod T` for an `e`-torsion section `g`. -/
theorem exists_torsion_of_pow_mem [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.Smooth k A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) [IsMonHom τ] [AlgebraicGeometry.IsAbelianVariety k B]
    (e : ℕ) (he : 0 < e) (y : Sections J) (hy : y ^ e ∈ trSub J B τ) :
    ∃ g : Sections J, g ^ e = 1 ∧ y / g ∈ trSub J B τ := by
  obtain ⟨a, ha⟩ := (mem_trSub J B τ _).1 hy
  obtain ⟨c, rfl⟩ := constPts_divisible B k a e he
  rw [traceAt_pow', map_pow] at ha
  set oy := PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) with hoy
  have hs : (oy y * (traceAt B J τ c)⁻¹) ^ e = 1 := by
    rw [mul_pow, inv_pow, ha, mul_inv_cancel]
  obtain ⟨g, hg⟩ := torsion_sections_descend k J (oy y * (traceAt B J τ c)⁻¹) e he hs
  have hg1 : g ^ e = 1 := by
    apply Glue.ofSection_injective_self (k := k) J
    rw [map_pow, ← hg, hs, map_one]
  refine ⟨g, hg1, (mem_trSub J B τ _).2 ⟨c, ?_⟩⟩
  rw [div_eq_mul_inv, map_mul, map_inv, ← hg, mul_inv_rev, inv_inv, mul_left_comm,
    mul_inv_cancel, mul_one]

/-- **Kernel helper (`hker`).** There is `N > 0` such that, for `x₀ ∈ J'(A_g)` with
`x₀ⁿ' = τ'(a')` (over `k`) and `y ∈ J(A)` restricting to `x₀ ≫ φ`, `y ^ (n' N)` is a trace. -/
theorem hker_aux [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.Smooth k A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) (hτ : IsMaxConstantPair' J B τ)
    (g : A) (hg : g ≠ 0)
    (J' : Over (Spec (CommRingCat.of (Localization.Away g)))) [GrpObj J']
    (φ : J' ⟶ Jloc g J) [IsMonHom φ]
    (B' : Over (Spec (CommRingCat.of k))) [GrpObj B']
    (τ' : (baseChangeFun k (Localization.Away g)).obj B' ⟶ J')
    (hτ' : IsMaxConstantPair' J' B' τ') :
    ∃ N : ℕ, 0 < N ∧ ∀ (x₀ : Sections J') (y : Sections J) (n' : ℕ) (a' : constPts B' k),
      PtsAt.ofSection J' (baseChangeHom (k := k) (A := Localization.Away g) k) x₀ ^ n' =
        traceAt B' J' τ' a' → secRes g J y = x₀ ≫ φ →
      ∃ a : constPts B k,
        PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) y ^ (n' * N) = traceAt B J τ a := by
  haveI hc := hτ'.isConstantPair
  haveI := hc.abelianVariety
  haveI := hc.isMonHom
  haveI : IsCommMonObj B' := inferInstance
  haveI : IsAbelianScheme (Jloc g J) := isAbelianScheme_Jloc g J
  obtain ⟨N, hN, h, hh, hlam⟩ := lam_factor J B τ hτ g hg B' (τ' ≫ φ)
  haveI : IsSeparated J.hom := inferInstance
  refine ⟨N, hN, ?_⟩
  intro x₀ y n' a' ha' hxy
  have hA : x₀ ^ n' =
      ptsToSections (evalAt (A' := Localization.Away g) τ'
        (constPtsMap (Algebra.ofId k (Localization.Away g)) a')) := by
    apply Glue.ofSection_injective_self (k := k) J'
    rw [map_pow, ofSection_sections_evalAt]
    exact ha'
  have hB : secRes g J y ^ n' =
      ptsToSections (evalAt (A' := Localization.Away g) (τ' ≫ φ)
        (constPtsMap (Algebra.ofId k (Localization.Away g)) a')) := by
    rw [hxy]
    have h1 : (x₀ ≫ φ) ^ n' = secMap φ (x₀ ^ n') := (map_pow (secMap φ) x₀ n').symm
    rw [h1, hA]
    show ptsToSections _ ≫ φ = _
    rw [ptsToSections_comp]
    rfl
  have hC : PtsAt.ofSection J (algebraMap A (Localization.Away g)) y ^ n' =
      locPt g J (evalAt (A' := Localization.Away g) (τ' ≫ φ)
        (constPtsMap (Algebra.ofId k (Localization.Away g)) a')) := by
    rw [← sectionsPullback_secRes g J y]
    exact sectionsPullback_pow_ptsToSections g J (secRes g J y) n' _ hB
  have hD : restrictPt g J (PtsAt.ofSection J (algebraMap A A) (y ^ (n' * N))) =
      restrictPt g J (evalAt (A' := A) τ (constPtsMap (Algebra.ofId k A) (a' ≫ h))) := by
    rw [← hlam a', ← hC, ← pow_mul]
    show PtsAt.map J _ _ _ = _
    rw [map_pow, map_pow, PtsAt.map_ofSection]
  have hE := eq_of_map_eq g hg J _ _ hD
  have hF := congrArg ptsToSections hE
  rw [Glue.ptsToSections_ofSection] at hF
  refine ⟨a' ≫ h, ?_⟩
  rw [← map_pow, hF, ofSection_sections_evalAt]

end CoverHelpers

/-- **S1: transfer of a Shioda–Tate datum along a quasi-surjective cover.**  `J/Spec A` an abelian
scheme with maximal constant pair `(B, τ)`; `J'/Spec A_g` (`g ≠ 0`) with a homomorphism
`φ : J' ⟶ J|_{A_g}` quasi-surjective on sections (`y ^ m ∈ φ(J'(A_g))`), and a maximal constant pair
`(B', τ')` of `J'` with a Shioda–Tate datum.  Then `J` has a Shioda–Tate datum.

Proof (lead, 2026-11-07; replaces the earlier proof that used a hom-level quasi-section `ψ`):
take `Q := Sections J ⧸ T`, `T := {y | ∃ a, ofSection y = traceAt B J τ a}` (a subgroup: `traceAt`
is multiplicative as `τ` is a homomorphism), `ψ := QuotientGroup.mk`, `n := 1`.  It remains to show
`Q` finitely generated, by `fg_quotient_of_quasiCover` (LangNeronCurveFG.lean) applied to
`G := Sections J'`, `H := Sections J`, `φ̃ := secRes⁻¹ ∘ secMap φ` (`secRes g J` is bijective:
sections of abelian schemes over the regular dimension-`1` domains `A`, `A_g` are the `K`-points,
`E123.sections_bijective_of_dim_le_one`), `ψ'` the datum of `J'`:
* `hker`: if `ψ' x = 1` then `x ^ n' = τ'(a')`, so `φ̃(x) ^ (n' N) ∈ T` by `lam_factor` — exactly
  Steps A, C, D, E, F of the previous proof (git history of this file, commit 6996b3349), with
  Step B replaced by `x` itself;
* `hqs` from the hypothesis (and bijectivity of `secRes`);
* `htor`: if `y ^ e ∈ T`, `y ^ e = τ(a)`, write `a = c ^ e` (`constPts_divisible`, `k = k̄`), so
  `(y · τ(c)⁻¹) ^ e = 1`; `e`-torsion sections are finite (`torsion_sections_finite_proof`,
  GlueTorsion.lean), so `{q | q ^ e = 1}` is the image of a finite set. -/
theorem hasSTDatum_of_cover [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.Smooth k A]
    [Ring.KrullDimLE 1 A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) (hτ : IsMaxConstantPair' J B τ)
    (g : A) (hg : g ≠ 0)
    (J' : Over (Spec (CommRingCat.of (Localization.Away g)))) [GrpObj J']
    (φ : J' ⟶ Jloc g J) [IsMonHom φ] (m : ℕ) (hm : 0 < m)
    (hqs : ∀ y : Sections (Jloc g J), ∃ x : Sections J', x ≫ φ = y ^ m)
    (B' : Over (Spec (CommRingCat.of k))) [GrpObj B']
    (τ' : (baseChangeFun k (Localization.Away g)).obj B' ⟶ J')
    (hτ' : IsMaxConstantPair' J' B' τ') (hd : HasSTDatum J' B' τ') :
    HasSTDatum J B τ := by
  classical
  haveI hc := hτ'.isConstantPair
  haveI := hτ.isConstantPair.isMonHom
  haveI := hτ.isConstantPair.abelianVariety
  haveI : Algebra.FiniteType k A := Algebra.FiniteType.of_finitePresentation
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : IsRegularRing A := isRegularRing_of_smooth_field k A
  haveI : IsIntegrallyClosed A := IsRegularRing.isIntegrallyClosed A
  let e : Sections J ≃* Sections (Jloc g J) :=
    MulEquiv.ofBijective (secRes g J) (secRes_bijective g hg J)
  obtain ⟨Q, hQ, hfg, ψ', n', hn', hker⟩ := hd
  obtain ⟨N, hN, hker2⟩ := hker_aux J B τ hτ g hg J' φ B' τ' hτ'
  let T := trSub J B τ
  let φ' : Sections J' →* Sections J := e.symm.toMonoidHom.comp (secMap φ)
  haveI : Group.FG (Sections J ⧸ T) := by
    refine fg_quotient_of_quasiCover (G := Abelianization (Sections J')) (H := Sections J)
      (Q := Q) (Abelianization.lift φ') (Abelianization.lift ψ') T (n := n' * N) (m := m)
      (Nat.mul_pos hn' hN) hm ?_ ?_ ?_
    · intro x hx
      obtain ⟨x₀, rfl⟩ : ∃ x₀, Abelianization.of x₀ = x := QuotientGroup.mk_surjective x
      rw [Abelianization.lift_apply_of] at hx ⊢
      obtain ⟨a', ha'⟩ := hker x₀ hx
      have hxy : secRes g J (φ' x₀) = x₀ ≫ φ := e.apply_symm_apply _
      obtain ⟨a, ha⟩ := hker2 x₀ (φ' x₀) n' a' ha' hxy
      exact (mem_trSub J B τ _).2 ⟨a, by rw [map_pow, ← ha]⟩
    · intro y
      obtain ⟨x₀, hx₀⟩ := hqs (secRes g J y)
      refine ⟨Abelianization.of x₀, ?_⟩
      rw [Abelianization.lift_apply_of]
      show e.symm (x₀ ≫ φ) = _
      rw [hx₀]
      have hsr : secRes g J y = e y := rfl
      rw [hsr, map_pow, e.symm_apply_apply]
    · intro ee hee
      refine (((Glue.torsion_sections_finite_proof (k := k) J ee hee).image
        (QuotientGroup.mk' T))).subset ?_
      intro q hq
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      have hy : y ^ ee ∈ T := by
        have : ((y ^ ee : Sections J) : Sections J ⧸ T) = 1 := by simpa using hq
        exact (QuotientGroup.eq_one_iff _).1 this
      obtain ⟨g', hg', hdiv⟩ := exists_torsion_of_pow_mem J B τ ee hee y hy
      refine ⟨g', hg', ?_⟩
      exact ((QuotientGroup.eq_iff_div_mem).2 hdiv).symm
  refine ⟨Sections J ⧸ T, inferInstance, this, QuotientGroup.mk' T, 1, one_pos, ?_⟩
  intro y hy
  obtain ⟨a, ha⟩ := (mem_trSub J B τ y).1 ((QuotientGroup.eq_one_iff y).1 hy)
  exact ⟨a, by rw [pow_one, ha]⟩

end KLOS.Descent

end
