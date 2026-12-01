
import Mathlib
import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Concentration
import LeanEval.Chowla.ChowlaDraft.Etale.PowerSumMultiset
import LeanEval.Chowla.ChowlaDraft.ShortInterval.VandermondePointCount
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.FrobeniusChart
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.ChartProjHom
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.MonicDatum
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.KummerPullback
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Projectivisation
import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Variants
import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafTransport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModulesCurves.ConstructibleCurves.LocallyConstantOpens

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Frobenius data for arrangement complements with a quadratic Kummer sheaf (task FROB-a)

General sub-lemmas (any general-position arrangement `A ⊂ ℙ^t` over an algebraic closure `k` of a
finite field `𝔽_q`, with a model over `𝔽_q`) used for `exists_frobenius_datum_vandermonde` and,
for the monic interval, the same way.

* `rowSum E rows`: the point count `∑_{x ∈ ℙ^t(E)} χ_E(∏ ℓ_i(x))` of the quadratic character of the
  product of the linear forms with coefficient vectors `rows` (as the cone sum divided by `|E|-1`).
* `ringChar_ne_two_of_isKummerSheaf` : a quadratic Kummer sheaf forces `char k ≠ 2`.
* `exists_frobenius_datum_of_model`: `ℚ_ℓ`-cohomology of the
  `𝔽_q`-model, mod-`ℓ` vs `ℚ_ℓ` dimension by concentration, Lefschetz trace formula.
* `exists_inverseRoots_vandermonde`: the point count of the Vandermonde
  arrangement over `𝔽_{q^n}` is `(-1)^{t-1} e_{t-1}(β^n)`.
-/

section

namespace ChowlaDraft
namespace LocalModel

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

universe u

/-- The Vandermonde rows `(α^j)_{j<t}` of the linear forms `∑ α^j x_j`, as the multiset of
coefficient vectors of an arrangement in `ℙ^{t-1}`. -/
def vandermondeRows {k : Type*} [Field k] (αs : Multiset k) (t : ℕ) : Multiset (Fin t → k) :=
  αs.map fun α j => α ^ (j : ℕ)

/-- The point count `|E|-1`-normalised cone sum `∑_{x ∈ E^n} χ_E(∏_{r ∈ rows} ∑_j r_j x_j) / (|E|-1)`
(= `∑_{x ∈ ℙ^{n-1}(E)} χ_E(∏ ℓ_r(x))` when the number of rows is even; `χ_E` the quadratic
character, which vanishes on the hyperplanes). -/
noncomputable def rowSum (E : Type*) [Field E] [Fintype E] [DecidableEq E] {n : ℕ}
    (rows : Multiset (Fin n → E)) : ℂ :=
  (∑ x : Fin n → E, ((quadraticChar E ((rows.map fun r => ∑ j, r j * x j).prod) : ℤ) : ℂ)) /
    ((Fintype.card E : ℂ) - 1)

/-- Transport of a multiset of rows along a field homomorphism. -/
def mapRows {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ} (rows : Multiset (Fin n → F)) :
    Multiset (Fin n → E) :=
  rows.map fun r j => algebraMap F E (r j)

/-- Extending the base field along a field extension `F → E` is injective on `n`-row coefficient matrices (entrywise map). -/
theorem mapRows_injective (F E : Type*) [Field F] [Field E] [Algebra F E] (n : ℕ) :
    Function.Injective (mapRows (F := F) (E := E) (n := n)) := by
  refine Multiset.map_injective ?_
  intro r r' h
  funext j
  exact (algebraMap F E).injective (congrFun h j)

/-- A quadratic Kummer sheaf on the complement of an arrangement over an algebraically closed field
forces characteristic `≠ 2` (the cover `y² = g` needs `2` to be a unit of `Γ(U)`, and `U ≠ ∅`).
(`U` is non-empty over an infinite field.) -/
theorem ringChar_ne_two_of_isKummerSheaf {k : Type u} [Field k] [IsAlgClosed k] {t r : ℕ}
    (A : GenPosArrangement k t r) {ℓ : ℕ} [Fact ℓ.Prime]
    {L : EtaleModules.{u, 0} (ZMod ℓ) A.U} (hL : A.IsKummerSheaf ℓ L) : ringChar k ≠ 2 := by
  intro h2
  obtain ⟨g, hu, -⟩ := hL.cover
  haveI : Nonempty A.U := (A.nonempty_opensOf Finset.univ).to_subtype
  haveI : Nontrivial Γ(A.U, ⊤) := by
    have : Nonempty (PrimeSpectrum Γ(A.U, ⊤)) :=
      Nonempty.map (Scheme.isoSpec A.U).hom.homeomorph.toFun inferInstance
    exact PrimeSpectrum.nonempty_iff_nontrivial.1 this
  have hc : (2 : k) = 0 := by
    have := (ringChar.spec k 2).2 (by rw [h2])
    simpa using this
  let φ : k →+* Γ(A.U, ⊤) :=
    (A.toSpec.appTop.hom).comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have : (2 : Γ(A.U, ⊤)) = 0 := by
    have h := congrArg φ hc
    rwa [map_ofNat, map_zero] at h
  rw [this] at hu
  exact not_isUnit_zero hu

/-- `r + 1` is even for an arrangement (odd exponents with even sum). -/
theorem _root_.ChowlaDraft.GenPosArrangement.even_succ {K : Type*} [Field K] {t r : ℕ} (A : GenPosArrangement K t r) :
    Even (r + 1) := by
  have h1 : Even (∑ i, (A.exponent i - 1)) :=
    Finset.even_sum _ fun i _ => (A.odd_exponent i).sub_odd odd_one
  have h2 : ∑ i, A.exponent i = ∑ i, (A.exponent i - 1) + ((r + 1 : ℕ) : ℤ) := by
    simp [Finset.sum_sub_distrib]
  have h3 := A.even_sum
  rw [h2] at h3
  have := (Int.even_add.1 h3).1 h1
  exact_mod_cast this


/-- For `t = 0`, the point of `ℙ^0` lies in every `D_+(f)` with `f` a product of forms. -/
theorem _root_.ChowlaDraft.GenPosArrangement.opensOf_eq_top_of_zero {k : Type u} [Field k] {r : ℕ}
    (A : GenPosArrangement k 0 r) (s : Finset (Fin (r + 1))) : A.opensOf s = ⊤ := by
  apply TopologicalSpace.Opens.ext
  ext x
  simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
  show x ∈ Proj.basicOpen (Arrangement.gradedPieces k 0) (∏ j ∈ s, A.formPoly j)
  rw [Proj.mem_basicOpen]
  have hI : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  have hX : (MvPolynomial.X 0 : MvPolynomial (Fin (0 + 1)) k) ∉ x.asHomogeneousIdeal := by
    intro hx
    apply x.not_irrelevant_le
    intro a ha
    have key : a ∈ Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin (0 + 1)) k)} := by
      rw [HomogeneousIdeal.mem_irrelevant_iff] at ha
      rw [show ({MvPolynomial.X 0} : Set (MvPolynomial (Fin (0 + 1)) k)) =
        MvPolynomial.X '' {0} by simp, MvPolynomial.mem_ideal_span_X_image]
      intro m hm
      refine ⟨0, rfl, fun h0 => ?_⟩
      have hm0 : m = 0 := by
        ext j
        have : j = 0 := Fin.ext (by have := j.2; omega)
        subst this; simpa using h0
      subst hm0
      have h1 := congrArg (fun p : MvPolynomial _ _ => p.coeff 0) ha
      have h2 := MvPolynomial.mem_support_iff.1 hm
      rw [GradedRing.proj_apply] at h1
      have h3 : ((DirectSum.decompose (Arrangement.gradedPieces k 0) a 0 :
          Arrangement.gradedPieces k 0 0) : MvPolynomial (Fin (0 + 1)) k) =
          MvPolynomial.homogeneousComponent 0 a :=
        MvPolynomial.decomposition.decompose'_apply a 0
      rw [h3, MvPolynomial.coeff_homogeneousComponent] at h1
      simp at h1
      exact h2 h1
    exact Ideal.span_le.2 (by simpa using hx) key
  intro hmem
  rcases (hI.prod_mem_iff).1 hmem with ⟨j, _, hj⟩
  have hf0 := A.formPoly_ne_zero j
  have e : A.formPoly j = MvPolynomial.C (A.form j 0) * MvPolynomial.X 0 := by
    simp [GenPosArrangement.formPoly]
  have hc : A.form j 0 ≠ 0 := fun h => hf0 (by rw [e, h]; simp)
  apply hX
  have : (MvPolynomial.X 0 : MvPolynomial (Fin (0 + 1)) k) =
      MvPolynomial.C (A.form j 0)⁻¹ * A.formPoly j := by
    rw [e, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc]; simp
  rw [this]
  exact Ideal.mul_mem_left _ _ hj

/-- For `t = 0`, the inclusion `U ⟶ U_i'` is an isomorphism (both are all of `ℙ^0`). -/
theorem _root_.ChowlaDraft.GenPosArrangement.isIso_incl_of_zero {k : Type u} [Field k] {r : ℕ}
    (A : GenPosArrangement k 0 r) (i : Fin (r + 1)) : IsIso (A.incl i) := by
  have h : A.opensWithout i ≤ A.opens := by
    exact le_top.trans_eq (A.opensOf_eq_top_of_zero Finset.univ).symm
  refine ⟨Scheme.homOfLE _ h, ?_, ?_⟩
  · rw [← cancel_mono (A.opens.ι)]; simp
  · rw [← cancel_mono ((A.opensWithout i).ι)]; simp

/-- **(Sub-lemma FROB-b2-i.)** A Kummer sheaf forces `1 ≤ t` (for `t = 0`, `U = Spec k` and
every `H_i` is empty, so `L` extends to `U_i' = U` and the `ramified` clause fails). -/
theorem _root_.ChowlaDraft.GenPosArrangement.one_le_of_isKummerSheaf {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]
    {t r : ℕ} (A : GenPosArrangement k t r) {L : EtaleModules.{u, 0} (ZMod ℓ) A.U}
    (hL : A.IsKummerSheaf ℓ L) : 1 ≤ t := by
  by_contra ht
  have ht0 : t = 0 := by omega
  subst ht0
  let i : Fin (r + 1) := 0
  haveI : IsIso (A.incl i) := A.isIso_incl_of_zero i
  set α := A.incl i with hα
  refine hL.ramified i ⟨(etaleModuleInverseImage.{u, 0} (ZMod ℓ) (inv α)).obj L, ?_, ?_⟩
  · exact Stacks.EtaleCohomology.isFiniteTypeLocallyConstantModuleSheaf_etaleModuleInverseImage
      (ZMod ℓ) (inv α) L hL.lisse
  · exact ⟨((etaleModuleInverseImageRestrictionIso.{u, 0} (ZMod ℓ) α).app _).symm ≪≫
      ((etaleModuleInverseImageCompIso'.{u, 0} (ZMod ℓ) α (inv α) (𝟙 _) (by simp)).app L).symm ≪≫
      (etaleModuleInverseImageIdIso.{u, 0} (ZMod ℓ) _).app L⟩

/-- **(Sub-lemma FROB-b2-ii.)** Cancellation: if `y² = g` is the double cover of `U`
(`2`, `ℓ` invertible, `ℓ ≠ 2`, `U` irreducible) and `π_* Λ ≅ Λ ⊞ L ≅ Λ ⊞ L'`, then `L ≅ L'`
(both are the `(-1)`-eigensheaf: characters of `π₁(U)` into `𝔽_ℓ^×` are determined by the
composition factors `{1, χ_L} = {1, χ_{L'}}`; alternatively `Hom(Λ, L) = 0`, so the composite
`Λ → π_*Λ ≅ Λ ⊞ L → Λ` is an automorphism and `L ≅ coker (unit)`). -/
theorem _root_.ChowlaDraft.GenPosArrangement.nonempty_iso_of_cover_iso {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) {t r : ℕ} (A : GenPosArrangement k t r) (g : Γ(A.U, ⊤)ˣ)
    (h2 : IsUnit (2 : Γ(A.U, ⊤))) (L L' : EtaleModules.{u, 0} (ZMod ℓ) A.U)
    (hL : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L))
    (hL' : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L')) :
    Nonempty (L ≅ L') := by
  obtain ⟨e⟩ := A.nonempty_cokernel_unit_iso_of_cover (ℓ := ℓ) (L := L) hℓ2 g h2 hL
  obtain ⟨e'⟩ := A.nonempty_cokernel_unit_iso_of_cover (ℓ := ℓ) (L := L') hℓ2 g h2 hL'
  exact ⟨e.symm ≪≫ e'⟩

section ChartPt

variable {k : Type u} [Field k] {Fq : Type*} [Field Fq] [Algebra Fq k] {t r : ℕ}
  (f : Fin (r + 1) → Fin (t + 1) → Fq) (M : Matrix (Fin (t + 1)) (Fin (t + 1)) Fq)

/-- The point `M · (1, y)` of `P^{t+1}`, `P = k[y][1/G]`. -/
noncomputable def chartPtM (G : MvPolynomial (Fin t) k) : Fin (t + 1) → PrincipalOpenRing k t G :=
  fun j => ∑ l, algebraMap k _ (algebraMap Fq k (M j l)) *
    (Fin.cons 1 (fun j => algebraMap (MvPolynomial (Fin t) k) (PrincipalOpenRing k t G)
      (MvPolynomial.X j)) : Fin (t + 1) → PrincipalOpenRing k t G) l

/-- Evaluating the form polynomial of the arrangement at the chart point of a matrix point gives the product of the corresponding linear forms. -/
theorem aeval_chartPtM_formPoly (A : GenPosArrangement k t r)
    (hf : ∀ i j, A.form i j = algebraMap Fq k (f i j)) (G : MvPolynomial (Fin t) k)
    (i : Fin (r + 1)) :
    MvPolynomial.aeval (chartPtM (Fq := Fq) M G) (A.formPoly i) =
      algebraMap (MvPolynomial (Fin t) k) (PrincipalOpenRing k t G)
        (MvPolynomial.map (algebraMap Fq k)
          (MvPolynomial.C (∑ j, f i j * M j 0) +
            ∑ l : Fin t, MvPolynomial.C (∑ j, f i j * M j l.succ) * MvPolynomial.X l)) := by
  set z : Fin (t + 1) → (PrincipalOpenRing k t G) := Fin.cons 1 (fun j => algebraMap (MvPolynomial (Fin t) k) (PrincipalOpenRing k t G)
    (MvPolynomial.X j)) with hz
  have hC : ∀ a : k, algebraMap (MvPolynomial (Fin t) k) (PrincipalOpenRing k t G) (MvPolynomial.C a) = algebraMap k (PrincipalOpenRing k t G) a :=
    fun a => (IsScalarTower.algebraMap_apply k (MvPolynomial (Fin t) k) (PrincipalOpenRing k t G) a).symm
  have hL : MvPolynomial.aeval (chartPtM (Fq := Fq) M G) (A.formPoly i) =
      ∑ l, algebraMap k (PrincipalOpenRing k t G) (algebraMap Fq k (∑ j, f i j * M j l)) * z l := by
    simp only [GenPosArrangement.formPoly, map_sum, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, chartPtM, hf, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [map_sum, map_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz, mul_assoc]
  rw [hL, Fin.sum_univ_succ]
  simp only [map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, hC, hz,
    Fin.cons_zero, Fin.cons_succ, mul_one]

end ChartPt

section ProjHomM

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Evaluation of the canonical ring map `K[X]_{(F)} → R` on `a / F^n`:
`φ(a/F^n) · g(F)^n = g(a)`. -/
theorem lift_away_mk {K R : Type*} [Field K] [CommRing R] {s : ℕ} {F : MvPolynomial (Fin (s + 1)) K}
    {d : ℕ} (hF : F ∈ Arrangement.gradedPieces K s d) (g : MvPolynomial (Fin (s + 1)) K →+* R)
    (hx : IsUnit (g F)) (n : ℕ) (a : MvPolynomial (Fin (s + 1)) K)
    (ha : a ∈ Arrangement.gradedPieces K s (n • d)) :
    ((IsLocalization.Away.lift (S := Localization.Away F) F (g := g) hx).comp
      (algebraMap (HomogeneousLocalization.Away (Arrangement.gradedPieces K s) F)
        (Localization.Away F))) (HomogeneousLocalization.Away.mk _ hF n a ha) * g F ^ n = g a := by
  have h1 : algebraMap _ (Localization.Away F) (HomogeneousLocalization.Away.mk _ hF n a ha) *
      algebraMap (MvPolynomial (Fin (s + 1)) K) _ (F ^ n) = algebraMap _ _ a := by
    have := IsLocalization.mk'_spec (Localization.Away F) a (⟨F ^ n, n, rfl⟩ : Submonoid.powers F)
    rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
      Localization.mk_eq_mk']
    exact this
  have h2 := congrArg (IsLocalization.Away.lift (S := Localization.Away F) F (g := g) hx) h1
  rw [map_mul, IsLocalization.Away.lift, IsLocalization.lift_eq, IsLocalization.lift_eq] at h2
  simpa only [map_pow, RingHom.comp_apply, IsLocalization.Away.lift] using h2

/-- **(FROB-b2-iii.)** The chart map `x ↦ [M(1,x)]`, `Spec k[y][1/G₀] ⟶ U`, is an
isomorphism (generalises `exists_iso_principalOpen_inv_eq_projMap`, which is the case `M = 1`). -/
theorem isIso_projMap_chartPtM {k : Type u} [Field k] {Fq : Type*} [Field Fq] [Algebra Fq k]
    {t r : ℕ} (A : GenPosArrangement k t r) (f : Fin (r + 1) → Fin (t + 1) → Fq)
    (hf : ∀ i j, A.form i j = algebraMap Fq k (f i j))
    (M : Matrix (Fin (t + 1)) (Fin (t + 1)) Fq) (hM : IsUnit M.det)
    (hM0 : ∀ l, ∑ j, f 0 j * M j l = if l = 0 then 1 else 0)
    (hx : IsUnit (MvPolynomial.aeval (chartPtM (Fq := Fq) M
      (MvPolynomial.map (algebraMap Fq k) (chartPoly f M))) A.prodForm)) :
    IsIso (A.projMap hx) := by
  classical
  set G0 := MvPolynomial.map (algebraMap Fq k) (chartPoly f M) with hG0
  set Mk : Matrix (Fin (t + 1)) (Fin (t + 1)) k := M.map (algebraMap Fq k) with hMk
  have hMk_det : IsUnit Mk.det := by
    have h : Mk.det = algebraMap Fq k M.det := (RingHom.map_det (algebraMap Fq k) M).symm
    rw [h]; exact hM.map _
  haveI : Invertible Mk.transpose :=
    Matrix.invertibleOfIsUnitDet _ (by rwa [Matrix.det_transpose])
  let L : (Fin (t + 1) → k) ≃ₗ[k] (Fin (t + 1) → k) :=
    Matrix.toLinearEquiv' Mk.transpose inferInstance
  have hL : ∀ v l, L v l = ∑ j, Mk j l * v j := fun v l => by
    simp [L, Matrix.toLinearEquiv', Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, mul_comm]
  have hLe : ∀ j, L (Pi.single j 1) = fun l => Mk j l := by
    intro j; ext l; simp [hL, Pi.single_apply]
  have hLf : ∀ i l, L (A.form i) l = algebraMap Fq k (∑ j, f i j * M j l) := by
    intro i l
    simp [hL, hf, Mk, map_sum, mul_comm]
  have hLsub : ∀ i, ChartIso.linSubst L.toLinearMap (A.formPoly i) =
      ChartIso.linForm (L (A.form i)) := fun i => ChartIso.linSubst_linForm _ _
  have hL0 : ChartIso.linSubst L.toLinearMap (A.formPoly 0) = MvPolynomial.X 0 := by
    rw [hLsub]
    have : L (A.form 0) = Pi.single 0 1 := by
      ext l
      rw [hLf, hM0]
      by_cases hl : l = 0
      · subst hl; simp
      · simp [hl, Pi.single_apply]
    rw [this, ChartIso.linForm_single]
  -- the point `chartPtM` is the pullback of `chartPt` along the linear substitution
  have hcomp : (MvPolynomial.aeval (chartPtM (Fq := Fq) M G0) :
      MvPolynomial (Fin (t + 1)) k →ₐ[k] PrincipalOpenRing k t G0) =
      (MvPolynomial.aeval (chartPt k t G0)).comp (ChartIso.linSubst L.toLinearMap) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ChartIso.linSubst_X, LinearEquiv.coe_coe, hLe, ChartIso.linForm,
      map_sum, map_mul, MvPolynomial.aeval_C, chartPtM]
    refine Finset.sum_congr rfl fun l _ => ?_
    rfl
  set F' := ChartIso.linSubst L.toLinearMap A.prodForm with hF'
  set P' : MvPolynomial (Fin (t + 1)) k :=
    ∏ i : Fin r, ChartIso.linSubst L.toLinearMap (A.formPoly i.succ) with hP'
  have hF'eq : F' = MvPolynomial.X 0 * P' := by
    rw [hF', GenPosArrangement.prodForm, map_prod, Fin.prod_univ_succ, hL0]
  have hF'mem : F' ∈ Arrangement.gradedPieces k t (r + 1) :=
    ChartIso.linSubst_mem _ A.prodForm_mem
  have hP : P' ∈ MvPolynomial.homogeneousSubmodule (Fin (t + 1)) k r := by
    have := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin r => ChartIso.linSubst L.toLinearMap (A.formPoly i.succ))
      (fun _ => 1) (fun i _ => by
        have h := ChartIso.linSubst_mem L.toLinearMap
          (d := 1) ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (A.formPoly_isHomogeneous i.succ))
        exact (MvPolynomial.mem_homogeneousSubmodule _ _).1 h)
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa using this
  have hG : ProjChart.dehom k t P' = G0 := by
    rw [hP', hG0, chartPoly, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hLsub, ChartIso.linForm, map_sum, Fin.sum_univ_succ]
    simp [hLf, MvPolynomial.map_C, map_sum]
  have hx' : IsUnit (MvPolynomial.aeval (chartPt k t G0) F') := by
    have h := AlgHom.congr_fun hcomp A.prodForm
    rw [hF', ← AlgHom.comp_apply, ← hcomp]
    exact hx
  have hval : ∀ p, MvPolynomial.aeval (chartPt k t G0) (ChartIso.linSubst L.toLinearMap p) =
      MvPolynomial.aeval (chartPtM (Fq := Fq) M G0) p := fun p => by
    rw [hcomp]; rfl
  have hFv : MvPolynomial.aeval (chartPt k t G0) (MvPolynomial.X 0 * P') =
      MvPolynomial.aeval (chartPtM (Fq := Fq) M G0) A.prodForm := by
    rw [← hF'eq, hF', hval]
  have hF'eq' : ChartIso.linSubst L.toLinearMap A.prodForm = MvPolynomial.X 0 * P' := hF'eq
  rw [hF'eq] at hF'mem hx'
  have hbij := bijective_projHomAux hP rfl hG hx'
  have hbij2 : Function.Bijective (A.projHom hx) := by
    have h := hbij.comp (ChartIso.awayEquiv L A.prodForm_mem hF'mem hF'eq').bijective
    convert h using 1
    funext a
    obtain ⟨n, p, hp, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective (Arrangement.gradedPieces k t) A.prodForm_mem a
    rw [Function.comp_apply, ChartIso.awayEquiv_mk]
    refine ((hx.pow n).mul_left_inj).1 ?_
    have e1 := lift_away_mk A.prodForm_mem
      (MvPolynomial.aeval (chartPtM (Fq := Fq) M G0) : MvPolynomial (Fin (t + 1)) k →ₐ[k] _).toRingHom
      hx n p hp
    have e2 := lift_away_mk hF'mem
      (MvPolynomial.aeval (chartPt k t G0) : MvPolynomial (Fin (t + 1)) k →ₐ[k] _).toRingHom
      hx' n _ (ChartIso.linSubst_mem L.toLinearMap hp)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hFv, hval] at e1 e2
    exact e1.trans e2.symm
  unfold GenPosArrangement.projMap
  haveI : IsIso (Spec.map (CommRingCat.ofHom (A.projHom hx))) :=
    inferInstanceAs (IsIso (Spec.map (RingEquiv.ofBijective _ hbij2).toCommRingCatIso.hom))
  infer_instance


end ProjHomM

attribute [local instance] HasDerivedCategory.standard in
/-- **(Sorried; geometric, task FROB-b2.)**  Let `A ⊂ ℙ^t` be a general-position arrangement over an
algebraically closed `k ⊇ 𝔽_q` with `𝔽_q`-rational forms `f`, `L` its quadratic Kummer sheaf, and
`M` an `𝔽_q`-rational invertible matrix with `ℓ_0 ∘ M = x_0` (`exists_chartMatrix`).  Then
`H^i_c(U, L) ≅ H^i_c(U_{G₀}, L_{G₀})` for `G₀ = chartPoly f M ∈ 𝔽_q[y₁..y_t]`.
Proof sketch: (i) the linear change of coordinates `M` identifies `A` with an arrangement whose
`0`-th form is `x_0` (`ChartIso`), and `exists_iso_principalOpen` gives `U ≅ U_{G₀}` over `k`;
(ii) `L` is the Kummer sheaf of `G₀` up to isomorphism: `L = L_g` for a unit `g = c ∏ (ℓ_i/ℓ_0)^{a_i}`
of `Γ(U)`, `c` is a square (`k` alg. closed), `a_i` odd by the `ramified` clause (a tame cover with
even `a_i` extends over `H_i`), so `g ≡ G₀` mod squares and `cokernelUnitCoverSqIso` applies;
(iii) `nonempty_compactCohomology_iso_of_iso`, `Kummer.HcIsoOfCompactification`. -/
theorem exists_iso_Hc_chartPoly {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k)) (hk : ringChar k ≠ 2)
    (Fq : Type*) [Field Fq] [Finite Fq] [Algebra Fq k] {t r : ℕ} (A : GenPosArrangement k t r)
    (f : Fin (r + 1) → Fin (t + 1) → Fq)
    (hf : ∀ i j, A.form i j = algebraMap Fq k (f i j))
    (L : EtaleModules.{u, 0} (ZMod ℓ) A.U) (hL : A.IsKummerSheaf ℓ L)
    (jc : CompactificationOf (Over.mk A.toSpec))
    (M : Matrix (Fin (t + 1)) (Fin (t + 1)) Fq) (hM : IsUnit M.det)
    (hM0 : ∀ l, ∑ j, f 0 j * M j l = if l = 0 then 1 else 0) (i : ℤ) :
    Nonempty (A.compactCohomology ℓ L jc i ≅
      Kummer.Hc k ℓ (MvPolynomial.map (algebraMap Fq k) (chartPoly f M)) hk i) := by
  classical
  set G₀ := MvPolynomial.map (algebraMap Fq k) (chartPoly f M) with hG₀
  have hr := A.even_succ
  obtain ⟨m, hm⟩ := id hr
  have ht : 1 ≤ t := A.one_le_of_isKummerSheaf hL
  have h2 : IsUnit (2 : Γ(A.U, ⊤)) := A.isUnit_two_gamma hk
  -- the chart point
  have h0 : MvPolynomial.aeval (chartPtM (Fq := Fq) M G₀) (A.formPoly 0) = 1 := by
    rw [aeval_chartPtM_formPoly f M A hf]
    have : (MvPolynomial.C (∑ j, f 0 j * M j 0) +
        ∑ l : Fin t, MvPolynomial.C (∑ j, f 0 j * M j l.succ) * MvPolynomial.X l :
          MvPolynomial (Fin t) Fq) = 1 := by
      simp [hM0, Fin.succ_ne_zero]
    rw [this]; simp
  have hprod : MvPolynomial.aeval (chartPtM (Fq := Fq) M G₀) A.prodForm =
      algebraMap (MvPolynomial (Fin t) k) (PrincipalOpenRing k t G₀) G₀ := by
    rw [GenPosArrangement.prodForm, map_prod, Fin.prod_univ_succ, h0, one_mul, hG₀, chartPoly,
      map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [aeval_chartPtM_formPoly f M A hf]
  have hx : IsUnit (MvPolynomial.aeval (chartPtM (Fq := Fq) M G₀) A.prodForm) := by
    rw [hprod]; exact Kummer.isUnit_G _
  haveI : IsIso (A.projMap hx) := isIso_projMap_chartPtM A f hf M hM hM0 hx
  let e : A.U ≅ Spec (.of (PrincipalOpenRing k t G₀)) := (asIso (A.projMap hx)).symm
  have he : e.hom ≫ specStructureMap k (PrincipalOpenRing k t G₀) = A.toSpec := by
    have := A.projMap_toSpec hx
    change inv (A.projMap hx) ≫ Spec.map (CommRingCat.ofHom (algebraMap k _)) = _
    rw [← this, IsIso.inv_hom_id_assoc]
  -- cover isomorphism for the canonical unit `gUnit`
  have hcovκ := hL.nonempty_cover_kummerUnit hℓ2 ⟨0, by omega⟩
  obtain ⟨u₁, hu₁⟩ := A.exists_sq_mul_kummerUnitU A.gUnit (A.oddAlong_gUnit ht hr) ⟨0, by omega⟩
  have hcovg := A.nonempty_cover_of_sq (A.kummerUnitU ⟨0, by omega⟩) A.gUnit u₁⁻¹ (by
    rw [hu₁]
    have h := u₁.mul_inv
    linear_combination (-(A.gUnit : Γ(A.U, ⊤)) * (1 + (u₁ : Γ(A.U, ⊤)) * ((u₁⁻¹ : Γ(A.U, ⊤)ˣ) : Γ(A.U, ⊤)))) * h)
    hcovκ
  -- the unit relation `p^#(gUnit) = G₀`
  have hpg := A.ΓSpecIso_projMap_gUnit hx (m := m) (by omega)
  rw [h0, one_pow, one_pow, mul_one, hprod] at hpg
  obtain ⟨L₀, ⟨hc₀⟩, ⟨hK⟩⟩ := exists_kummerSheaf_pullback_aux (ℓ := ℓ) A hℓ2 hk G₀
    (A.projMap hx) A.gUnit 1 h2 (by simpa using hpg)
  obtain ⟨hres⟩ := nonempty_restriction_iso_of_iso e (Kummer.kummerSheaf k ℓ G₀ hk) L₀ ⟨hK⟩
  obtain ⟨hLL₀⟩ := A.nonempty_iso_of_cover_iso hℓ2 A.gUnit h2 L L₀ hcovg ⟨hc₀⟩
  obtain ⟨iso⟩ := nonempty_compactCohomology_iso_of_iso k ℓ A.toSpec
    (specStructureMap k (PrincipalOpenRing k t G₀)) e he jc (Kummer.compactification k G₀)
    (Kummer.kummerSheaf k ℓ G₀ hk) i
  exact ⟨((compactlySupportedCohomologyGroup.{u, 0} k A.toSpec jc (ZMod ℓ) i).mapIso
    ((DerivedCategory.Plus.singleFunctor _ 0).mapIso (hLL₀ ≪≫ hres.symm))) ≪≫ iso.symm⟩

/-- **Steps (2)–(4) of FROB-b; general, reusable for MON.**  Let `k` be an algebraic
closure of a finite field `𝔽_q` and `A ⊂ ℙ^t` a general-position arrangement over `k` whose
linear forms have coefficients `f i j` in `𝔽_q` (an `𝔽_q`-model), `L` its quadratic Kummer sheaf
(mod `ℓ`, `ℓ` odd, invertible in `k`), `jc` a compactification.  Then there is a finite-dimensional
vector space `W` over a field `K ⊆ ℂ` (the `ℚ_ℓ`-cohomology of the `ℓ`-adic Kummer sheaf of the
`𝔽_q`-model) with an invertible Frobenius `F`, such that
* `dim_{ℤ/ℓ} H^t_c(U, L) ≤ dim_K W` (concentration `isZero_Hc_of_ne` ⇒ torsion-free `ℤ_ℓ`-cohomology);
* Lefschetz trace formula: for every finite extension `E/𝔽_q` of degree `n`,
  `tr(F^n | W) = (-1)^t ∑_{x ∈ U(E)} χ_E(∏ ℓ_i(x))`.

Proof: choose an `𝔽_q`-rational affine chart (`exists_chartMatrix`); the point count becomes the
affine one (`sum_chi_chartPoly`), the cohomology becomes that of the affine Kummer sheaf of
`chartPoly f M` (`exists_iso_Hc_chartPoly`), and `exists_frobenius_datum_kummer`
(MonicDatum.lean) provides the datum. -/
theorem exists_frobenius_datum_of_model {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (hℓK : IsUnit (ℓ : k)) (Fq : Type*) [Field Fq] [Finite Fq] [Algebra Fq k]
    [Algebra.IsAlgebraic Fq k] {t r : ℕ} (A : GenPosArrangement k t r)
    (f : Fin (r + 1) → Fin (t + 1) → Fq)
    (hf : ∀ i j, A.form i j = algebraMap Fq k (f i j))
    (L : EtaleModules.{u, 0} (ZMod ℓ) A.U) (hL : A.IsKummerSheaf ℓ L)
    (jc : CompactificationOf (Over.mk A.toSpec)) :
    ∃ (K : Type) (_ : Field K) (ι : K →+* ℂ) (W : Type) (_ : AddCommGroup W) (_ : Module K W)
      (_ : FiniteDimensional K W) (F : Module.End K W),
      Module.finrank (ZMod ℓ) (A.compactCohomology ℓ L jc (t : ℤ)) ≤ Module.finrank K W ∧
      IsUnit F ∧
      ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E] [Algebra Fq E],
        ∀ n ≥ 1, Module.finrank Fq E = n →
          ι (LinearMap.trace K W (F ^ n)) =
            (-1) ^ t * rowSum E (mapRows (Finset.univ.val.map f)) := by
  classical
  have hk : ringChar k ≠ 2 := ringChar_ne_two_of_isKummerSheaf A hL
  -- `r + 1` is even
  have hr : Even (r + 1) := by
    have h1 : Even (∑ i, (A.exponent i - 1)) :=
      Finset.even_sum _ fun i _ => (A.odd_exponent i).sub_odd odd_one
    have h2 : ∑ i, A.exponent i = ∑ i, (A.exponent i - 1) + ((r + 1 : ℕ) : ℤ) := by
      simp [Finset.sum_sub_distrib]
    have h3 := A.even_sum
    rw [h2] at h3
    have := (Int.even_add.1 h3).1 h1
    exact_mod_cast this
  -- the chart
  have hf0 : f 0 ≠ 0 := by
    intro h
    have h1 : A.form 0 = 0 := by funext j; simp [hf, h]
    have := (A.genPos {0} (by simp)).ne_zero ⟨0, by simp⟩
    exact this h1
  obtain ⟨M, hM, hM0⟩ := exists_chartMatrix (f 0) hf0
  have hiso := exists_iso_Hc_chartPoly hℓ2 hℓK hk Fq A f hf L hL jc M hM hM0
  have hconc : ∀ i : ℤ, i ≠ t →
      Subsingleton (Kummer.Hc k ℓ (MvPolynomial.map (algebraMap Fq k) (chartPoly f M)) hk i) := by
    intro i hi
    obtain ⟨e⟩ := hiso i
    exact ModuleCat.subsingleton_of_isZero ((A.isZero_Hc_of_ne hℓ2 hℓK hL jc i hi).of_iso e.symm)
  obtain ⟨K, _, ι, W, _, _, _, F, hle, hF, htr⟩ :=
    exists_frobenius_datum_kummer (ℓ := ℓ) hℓ2 hℓK hk Fq (chartPoly f M) hconc
  obtain ⟨e⟩ := hiso t
  refine ⟨K, inferInstance, ι, W, inferInstance, inferInstance, inferInstance, F, ?_, hF,
    fun E _ _ _ _ n hn hdeg => ?_⟩
  · rw [LinearEquiv.finrank_eq e.toLinearEquiv]; exact hle
  · rw [htr E n hn hdeg]
    congr 1
    have hc : ((Fintype.card E : ℂ) - 1) ≠ 0 := by
      have : (1 : ℕ) < Fintype.card E := Fintype.one_lt_card
      intro h
      have : (Fintype.card E : ℂ) = 1 := by linear_combination h
      exact absurd (by exact_mod_cast this : Fintype.card E = 1) (by omega)
    have hs := sum_chi_chartPoly (E := E) hr f M hM hM0
    have hprod : ∀ x : Fin (t + 1) → E,
        ((mapRows (E := E) (Finset.univ.val.map f)).map fun r => ∑ j, r j * x j).prod =
          ∏ i, ∑ j, algebraMap Fq E (f i j) * x j := by
      intro x
      simp only [mapRows, Multiset.map_map]
      rfl
    unfold rowSum
    simp_rw [hprod]
    rw [hs, mul_div_cancel_left₀ _ hc]

/-- **(Sorried, `L1(2)`; see `ShortInterval/ExtensionPointCounts.lean`, `centralIntervalSum_extension`.)**
For `d` distinct elements `α` of a finite field `𝔽_q` of odd characteristic, `d` even,
`s + 1 ≤ d`, the signed point count of the Vandermonde arrangement in `ℙ^s` over every extension
`E/𝔽_q` is `(-1)^s e_s(β^{[E:𝔽_q]})` for one multiset `β` of `d - 2` non-zero complex numbers (the
inverse roots of the `L`-function of `χ(· mod ∏(X - α))`, without its trivial zero `1`; the
telescoping `∑_{j ≤ s} (-1)^j (e_j(β) + e_{j-1}(β)) = (-1)^s e_s(β)`). -/
theorem exists_inverseRoots_vandermonde (Fq : Type*) [Field Fq] [Finite Fq] (hFq : ringChar Fq ≠ 2)
    {αs : Multiset Fq} (hnd : αs.Nodup) {s : ℕ} (hs : s + 1 ≤ Multiset.card αs)
    (heven : Even (Multiset.card αs)) :
    ∃ β : Multiset ℂ, (0 : ℂ) ∉ β ∧ Multiset.card β = Multiset.card αs - 2 ∧
      ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E] [Algebra Fq E],
        rowSum E (mapRows (vandermondeRows αs (s + 1))) =
          (-1) ^ s * ((esymmMultiset β s).map (· ^ Module.finrank Fq E)).sum := by
  classical
  letI := Fintype.ofFinite Fq
  obtain ⟨β, h0, hc, h⟩ := ChowlaAndTwinPrimeOverFqT.exists_vandermondeSum_inverseRoots hFq hnd hs heven
  refine ⟨β, h0, hc, fun E _ _ _ _ => ?_⟩
  have hE : (Fintype.card E : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast Fintype.one_lt_card.ne')
  unfold rowSum
  rw [div_eq_iff hE, mul_comm]
  rw [← h E]
  simp only [mapRows, vandermondeRows, Multiset.map_map, Function.comp_def, map_pow]


end LocalModel
end ChowlaDraft
