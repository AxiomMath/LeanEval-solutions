module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibreSetup
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.CurveSheaf.PointSum
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ResidueTrdeg
public import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.PointCount

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Point count on the fibre `X'_y`: scheme ↔ ring dictionary and the closed-point sum

The fibre of `X'_g → U_g` over `y` is `Spec A`, `A = famRing b` (`b` the image of `r`
in `κ = fibreKappa g y`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum

section Dict

variable {p : ℕ} [Fact p.Prime] (g : (ZMod p)[X]) (y : lineScheme p g)

/-- `κ(y)` as `Ideal.ResidueField`. -/
abbrev fibrePrime : PrimeSpectrum (lineRing p g) := y

/-- `κ(y)` as `Ideal.ResidueField`. -/
abbrev fibreKappa : Type := (fibrePrime g y).asIdeal.ResidueField

/-- The image `b` of `r` in `κ(y)`. -/
def fibreB : fibreKappa g y := algebraMap (lineRing p g) (fibreKappa g y) (lineParam g)

/-- The coordinate ring of the fibre. -/
abbrev fibreRing : Type := famRing (fibreB g y)

/-- The ring map `fullRing → A` inducing the fibre ↪ `X'_full`. -/
def fibreTheta : fullRing p →+* fibreRing g y :=
  (famMap (algebraMap (lineRing p g) (fibreKappa g y)) (lineParam g)).comp
    (famMap (algebraMap (ZMod p)[X] (lineRing p g)) (Polynomial.X : (ZMod p)[X]))

theorem fibre_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (famMap (algebraMap (lineRing p g) (fibreKappa g y))
        (lineParam g))))
      (famStructure (fibreKappa g y) (fibreB g y) ≫
        Spec.map (Scheme.Spec.residueFieldIso (.of (lineRing p g)) y).hom)
      (famHom g) ((lineScheme p g).fromSpecResidueField y) := by
  have h1 := isPullback_famStructure (a := lineParam g) (K := (fibreKappa g y))
  have h2 : IsPullback (Spec.map (Scheme.Spec.residueFieldIso (.of (lineRing p g)) y).hom)
      (Spec.map (CommRingCat.ofHom (algebraMap (lineRing p g) (fibreKappa g y))))
      ((lineScheme p g).fromSpecResidueField y) (𝟙 _) := by
    have : IsIso (Spec.map (Scheme.Spec.residueFieldIso (.of (lineRing p g)) y).hom) :=
        inferInstance
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    rw [Category.comp_id, ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField
        (.of (lineRing p g)) y,
      ← Spec.map_comp_assoc, Iso.inv_hom_id]
    simp
  have := h1.flip.paste_horiz h2
  rw [Category.comp_id] at this
  exact this.flip

/-- The fibre of `X'_g → U_g` over `y` is `Spec A`. -/
def fibreIso : (famHom g).fiber y ≅ Spec (.of (fibreRing g y)) :=
  (IsPullback.of_hasPullback (famHom g) ((lineScheme p g).fromSpecResidueField y)).isoIsPullback _ _
    (fibre_isPullback g y)

/-- `κ(y) → A`, as a ring map out of the scheme-theoretic residue field. -/
def fibrePsi : (Spec (.of (lineRing p g))).residueField y ⟶ .of (fibreRing g y) :=
  (Scheme.Spec.residueFieldIso (.of (lineRing p g)) y).hom ≫
    CommRingCat.ofHom (algebraMap (fibreKappa g y) (fibreRing g y))

theorem fibreIso_fst :
    (fibreIso g y).hom ≫ Spec.map (CommRingCat.ofHom
        (famMap (algebraMap (lineRing p g) (fibreKappa g y)) (lineParam g))) =
      (famHom g).fiberι y :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

theorem fibreIso_snd :
    (fibreIso g y).hom ≫ Spec.map (fibrePsi g y) = (famHom g).fiberToSpecResidueField y := by
  have := IsPullback.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback (famHom g)
      ((lineScheme p g).fromSpecResidueField y)) (fibre_isPullback g y)
  rw [fibrePsi, Spec.map_comp]
  exact this

theorem residueDegree_of_isIso' {A B : Scheme.{0}} (h : A ⟶ B) [IsIso h] (x : A) :
    h.residueDegree x = 1 := by
  have hc := Stacks.Chow.residueDegree_comp h (inv h) x
  rw [IsIso.hom_inv_id, Scheme.Hom.residueDegree_id] at hc
  exact Nat.eq_one_of_mul_eq_one_left hc.symm

/-- **Degree of a closed point of the fibre** over `κ(y)`: `[κ(z) : κ(y)] = [A/Q : κ]`. -/
theorem fibre_residueDegree_eq (z : (famHom g).fiber y)
    (hQ : ((fibreIso g y).hom.base z).asIdeal.IsMaximal) :
    residueDegree ((famHom g).fiberToSpecResidueField y) z =
      letI : Algebra (fibreKappa g y) (fibreRing g y ⧸ ((fibreIso g y).hom.base z).asIdeal) :=
        Ideal.Quotient.algebra _
      Module.finrank (fibreKappa g y) (fibreRing g y ⧸ ((fibreIso g y).hom.base z).asIdeal) := by
  refine (Stacks.BombieriStepanov.residueDegree_eq_residueDegree
    ((famHom g).fiberToSpecResidueField y) z).trans ?_
  have e1 : ((famHom g).fiberToSpecResidueField y).residueDegree z =
      ((fibreIso g y).hom ≫ Spec.map (fibrePsi g y)).residueDegree z :=
    congrArg (fun h => Scheme.Hom.residueDegree h z) (fibreIso_snd g y).symm
  have e2 := Stacks.Chow.residueDegree_comp (fibreIso g y).hom (Spec.map (fibrePsi g y)) z
  have e3 := residueDegree_of_isIso' (fibreIso g y).hom z
  let : Algebra ((Spec (.of (lineRing p g))).residueField y) (fibreRing g y) :=
    (fibrePsi g y).hom.toAlgebra
  have e4 := Stacks.Chow.residueDegree_specMap_of_isField (fibrePsi g y) rfl (Field.toIsField _) _
      hQ
  refine (e1.trans (e2.trans ((congrArg₂ (· * ·) e4 e3).trans (mul_one _)))).trans ?_
  exact Algebra.finrank_eq_of_equiv_equiv
    (Scheme.Spec.residueFieldIso (.of (lineRing p g)) y).commRingCatIsoToRingEquiv
        (RingEquiv.refl _)
    (RingHom.ext fun r => rfl)

section Finite

variable [Finite (fibreKappa g y)]

/-- Maximal quotients of the fibre ring are finite fields. -/
theorem fibre_finite_quotient (Q : Ideal (fibreRing g y)) [Q.IsMaximal] : Finite
    (fibreRing g y ⧸ Q) := by
  let : Field (fibreRing g y ⧸ Q) := Ideal.Quotient.field Q
  have : Algebra.FiniteType (fibreKappa g y) (fibreRing g y ⧸ Q) := by
    have : Algebra.FiniteType (fibreKappa g y) (fibreRing g y) := finiteType_famRing _ _
    exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (fibreKappa g y) Q)
      (Ideal.Quotient.mkₐ_surjective _ _)
  have := finite_of_finite_type_of_isJacobsonRing (fibreKappa g y) (fibreRing g y ⧸ Q)
  exact Module.finite_of_finite (fibreKappa g y)

end Finite

end Dict

section Degree

variable {p : ℕ} [Fact p.Prime] {R A : Type} [CommRing R] [CommRing A] [Algebra (ZMod p) R]
  [Algebra (ZMod p) A]

theorem comap_isMaximal_of_finite (θ : R →+* A) (Q : Ideal A) [Q.IsMaximal] [Finite (A ⧸ Q)] :
    (Q.comap θ).IsMaximal := by
  have hinj : Function.Injective (Ideal.quotientMap Q θ le_rfl) := Ideal.quotientMap_injective
  have : IsDomain (R ⧸ Q.comap θ) := hinj.isDomain _
  have : Finite (R ⧸ Q.comap θ) := Finite.of_injective _ hinj
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

/-- The residue degree of `Spec θ` at a maximal point:
`[κ(Q) : κ(θ⁻¹Q)] · [R/θ⁻¹Q : 𝔽_p] = [A/Q : 𝔽_p]`. -/
theorem residueDegree_specMap_mul (θ : R →+* A) (hθ : θ.comp (algebraMap (ZMod p) R) = algebraMap
    (ZMod p) A)
    (Q : Spec (.of A)) (hQ : Q.asIdeal.IsMaximal) [Finite (A ⧸ Q.asIdeal)] :
    (Spec.map (CommRingCat.ofHom θ)).residueDegree Q *
        Module.finrank (ZMod p) (R ⧸ ((Spec.map (CommRingCat.ofHom θ)).base Q).asIdeal) =
      Module.finrank (ZMod p) (A ⧸ Q.asIdeal) := by
  have hP : ((Spec.map (CommRingCat.ofHom θ)).base Q).asIdeal.IsMaximal :=
    comap_isMaximal_of_finite θ Q.asIdeal
  have hcomp : Spec.map (CommRingCat.ofHom θ) ≫ Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) R))
      =
      Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) A)) := by
    rw [← Spec.map_comp]; congr 1; exact CommRingCat.hom_ext hθ
  have e1 := Stacks.Chow.residueDegree_comp (Spec.map (CommRingCat.ofHom θ))
    (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) R))) Q
  rw [hcomp] at e1
  have e2 := Stacks.Chow.residueDegree_specMap_of_isField (R := CommRingCat.of (ZMod p))
      (A := CommRingCat.of A)
    (CommRingCat.ofHom (algebraMap (ZMod p) A)) rfl (Field.toIsField _) Q hQ
  have e3 := Stacks.Chow.residueDegree_specMap_of_isField (R := CommRingCat.of (ZMod p))
      (A := CommRingCat.of R)
    (CommRingCat.ofHom (algebraMap (ZMod p) R)) rfl (Field.toIsField _) _ hP
  rw [e2, e3] at e1
  rw [e1, mul_comm]

end Degree

section Generic

variable {κ A K : Type} [Field κ] [Finite κ] [CommRing A] [Algebra κ A] [Field K] [Finite K]
    [Algebra κ K]

omit [Finite κ] in
theorem ker_algHom_isMaximal (ψ : A →ₐ[κ] K) : (RingHom.ker (ψ : A →+* K)).IsMaximal := by
  have hinj : Function.Injective (RingHom.kerLift (ψ : A →+* K)) := RingHom.kerLift_injective _
  have : IsDomain (A ⧸ RingHom.ker (ψ : A →+* K)) := hinj.isDomain _
  have : Finite (A ⧸ RingHom.ker (ψ : A →+* K)) := Finite.of_injective _ hinj
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

/-- The closed point of `Spec A` below `ψ : A → K` (the kernel of `ψ`). -/
def kerPt' (ψ : A →ₐ[κ] K) : closedPoints (Spec (.of A)) :=
  ⟨⟨RingHom.ker (ψ : A →+* K), RingHom.ker_isPrime _⟩,
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 (ker_algHom_isMaximal ψ)⟩

/-- The fibre of `kerPt'` over `Q` is the set of `κ`-embeddings `A/Q → K`. -/
def kerPtFibreEquiv' (Q : closedPoints (Spec (.of A))) :
    {ψ : A →ₐ[κ] K // kerPt' ψ = Q} ≃ ((A ⧸ Q.1.asIdeal) →ₐ[κ] K) := by
  have hmax : Q.1.asIdeal.IsMaximal :=
    PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 Q.2
  letI : Field (A ⧸ Q.1.asIdeal) := Ideal.Quotient.field Q.1.asIdeal
  have hker : ∀ ψ : A →ₐ[κ] K, kerPt' ψ = Q → RingHom.ker (ψ : A →+* K) = Q.1.asIdeal :=
    fun ψ h => congrArg (fun z : closedPoints (Spec (.of A)) => z.1.asIdeal) h
  exact
  { toFun := fun ψ => Ideal.Quotient.liftₐ _ ψ.1 (fun a ha => by
      rw [← hker ψ.1 ψ.2] at ha
      exact ha)
    invFun := fun ψ => ⟨ψ.comp (Ideal.Quotient.mkₐ κ _), by
      apply Subtype.ext
      apply PrimeSpectrum.ext
      change RingHom.ker _ = _
      ext a
      rw [RingHom.mem_ker]
      change ψ (Ideal.Quotient.mk _ a) = 0 ↔ _
      rw [map_eq_zero_iff ψ ψ.injective, Ideal.Quotient.eq_zero_iff_mem]⟩
    left_inv := fun ψ => Subtype.ext (Ideal.Quotient.liftₐ_comp _ _ _)
    right_inv := fun ψ => Ideal.Quotient.algHom_ext _ (Ideal.Quotient.liftₐ_comp _ _ _) }

omit [Finite κ] in
theorem natCard_kerPt_fibre' (Q : closedPoints (Spec (.of A))) :
    Nat.card {ψ : A →ₐ[κ] K // kerPt' ψ = Q} =
      if Module.finrank κ (A ⧸ Q.1.asIdeal) ∣ Module.finrank κ K then
        Module.finrank κ (A ⧸ Q.1.asIdeal) else 0 := by
  have hmax : Q.1.asIdeal.IsMaximal :=
    PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 Q.2
  let : Field (A ⧸ Q.1.asIdeal) := Ideal.Quotient.field Q.1.asIdeal
  rw [Nat.card_congr (kerPtFibreEquiv' Q)]
  split_ifs with h
  · exact FiniteField.natCard_algHom_of_finrank_dvd h
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun ψ => h (FiniteField.nonempty_algHom_iff_finrank_dvd.1 ⟨ψ⟩)⟩

variable [Finite (A →ₐ[κ] K)]

omit [Finite κ] in
theorem finite_setOf_dvd :
    {Q : closedPoints (Spec (.of A)) | Module.finrank κ (A ⧸ Q.1.asIdeal) ∣ Module.finrank κ
        K}.Finite := by
  refine (Set.finite_range (kerPt' (κ := κ) (A := A) (K := K))).subset fun Q hQ => ?_
  have hmax : Q.1.asIdeal.IsMaximal :=
    PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 Q.2
  let : Field (A ⧸ Q.1.asIdeal) := Ideal.Quotient.field Q.1.asIdeal
  have hQ' : Module.finrank κ (A ⧸ Q.1.asIdeal) ∣ Module.finrank κ K := hQ
  have h := natCard_kerPt_fibre' (κ := κ) (A := A) (K := K) Q
  simp only [hQ', ↓reduceIte] at h
  have hpos : 0 < Module.finrank κ (A ⧸ Q.1.asIdeal) :=
    Nat.pos_of_dvd_of_pos hQ' Module.finrank_pos
  by_contra hne
  have : IsEmpty {ψ : A →ₐ[κ] K // kerPt' ψ = Q} :=
    ⟨fun ⟨ψ, hψ⟩ => hne ⟨ψ, hψ⟩⟩
  have := Nat.card_of_isEmpty (α := {ψ : A →ₐ[κ] K // kerPt' ψ = Q})
  omega

omit [Finite κ] in
open Classical in
/-- Sum over `κ`-algebra maps `A → K`, grouped by the closed point `ker ψ`. -/
theorem sum_algHom_eq_finsum {S : Type*} [CommRing S] [Fintype (A →ₐ[κ] K)]
    (f : closedPoints (Spec (.of A)) → S) :
    ∑ ψ : A →ₐ[κ] K, f (kerPt' ψ) =
      ∑ᶠ (Q : closedPoints (Spec (.of A))) (_ : Module.finrank κ (A ⧸ Q.1.asIdeal) ∣ Module.finrank
          κ K),
        (Module.finrank κ (A ⧸ Q.1.asIdeal) : S) * f Q := by
  have hfin := finite_setOf_dvd (κ := κ) (A := A) (K := K)
  have hmaps : ∀ ψ ∈ (Finset.univ : Finset (A →ₐ[κ] K)), kerPt' ψ ∈ hfin.toFinset := by
    intro ψ _
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    by_contra h
    have := natCard_kerPt_fibre' (κ := κ) (A := A) (K := K) (kerPt' ψ)
    simp only [h, ↓reduceIte] at this
    have h2 : Nonempty {ψ' : A →ₐ[κ] K // kerPt' ψ' = kerPt' ψ} := ⟨⟨ψ, rfl⟩⟩
    have := Nat.card_pos (α := {ψ' : A →ₐ[κ] K // kerPt' ψ' = kerPt' ψ})
    omega
  have hS : (∑ᶠ (Q : closedPoints (Spec (.of A)))
      (_ : Module.finrank κ (A ⧸ Q.1.asIdeal) ∣ Module.finrank κ K),
        (Module.finrank κ (A ⧸ Q.1.asIdeal) : S) * f Q) =
      ∑ Q ∈ hfin.toFinset, (Module.finrank κ (A ⧸ Q.1.asIdeal) : S) * f Q :=
    finsum_mem_eq_finite_toFinset_sum (fun Q => (Module.finrank κ (A ⧸ Q.1.asIdeal) : S) * f Q) hfin
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, hS]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hQ
  have hc : (Finset.univ.filter (fun ψ : A →ₐ[κ] K => kerPt' ψ = Q)).card =
      Module.finrank κ (A ⧸ Q.1.asIdeal) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_kerPt_fibre']
    simp only [show Module.finrank κ (A ⧸ Q.1.asIdeal) ∣ Module.finrank κ K from hQ,
      ↓reduceIte]
  rw [Finset.sum_congr rfl (g := fun _ => f Q) (fun ψ hψ => by rw [(Finset.mem_filter.1 hψ).2]),
    Finset.sum_const, hc, nsmul_eq_mul]

end Generic

section Norm

open DirichletWeylBound.CharSum.Assembly

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (ZMod p) R]

omit [Algebra (ZMod p) R] in
theorem ker_isMaximal_galoisField {M : ℕ} (σ : R →+* GaloisField p M) :
    (RingHom.ker σ).IsMaximal := by
  have hinj : Function.Injective (RingHom.kerLift σ) := RingHom.kerLift_injective _
  have : IsDomain (R ⧸ RingHom.ker σ) := hinj.isDomain _
  have : Finite (R ⧸ RingHom.ker σ) := Finite.of_injective _ hinj
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

/-- Norm tower for a ring map `σ : R → 𝔽_{p^M}`:
`Nm(σ u) = Nm_{R/ker σ}(u)^{M / [R/ker σ : 𝔽_p]}`. -/
theorem norm_ringHom_galoisField {M : ℕ} (hM : 1 ≤ M) (σ : R →+* GaloisField p M) (u : R) :
    Algebra.norm (ZMod p) (σ u) =
      Algebra.norm (ZMod p) (Ideal.Quotient.mk (RingHom.ker σ) u) ^
        (M / Module.finrank (ZMod p) (R ⧸ RingHom.ker σ)) := by
  have := ker_isMaximal_galoisField σ
  let : Field (R ⧸ RingHom.ker σ) := Ideal.Quotient.field (RingHom.ker σ)
  let σa : R →ₐ[ZMod p] GaloisField p M :=
    { σ with commutes' := fun r => congrFun (congrArg DFunLike.coe
        (RingHom.ext_zmod (σ.comp (algebraMap (ZMod p) R))
          (algebraMap (ZMod p) (GaloisField p M)))) r }
  let τ : (R ⧸ RingHom.ker σ) →ₐ[ZMod p] GaloisField p M :=
    Ideal.Quotient.liftₐ (RingHom.ker σ) σa (fun a ha => ha)
  have h := Sheaf.norm_algHom_galoisField hM τ (Ideal.Quotient.mk (RingHom.ker σ) u)
  exact h

theorem liftChar_ringHom_galoisField {M : ℕ} (hM : 1 ≤ M) (χ : MulChar (ZMod p) ℂ)
    (σ : R →+* GaloisField p M) (u : R) :
    Assembly.liftChar χ M (σ u) =
      χ (Algebra.norm (ZMod p) (Ideal.Quotient.mk (RingHom.ker σ) u)) ^
        (M / Module.finrank (ZMod p) (R ⧸ RingHom.ker σ)) := by
  rw [Sheaf.liftChar_apply_eq_norm χ hM, norm_ringHom_galoisField hM σ u, map_pow]

end Norm

section QSide

open DirichletWeylBound.CharSum.Assembly

variable {p : ℕ} [Fact p.Prime] {R A κ : Type} [CommRing R] [Algebra (ZMod p) R] [CommRing A]
  [Algebra (ZMod p) A] [Field κ] [Finite κ] [Algebra (ZMod p) κ] [Algebra κ A]
  [IsScalarTower (ZMod p) κ A] [Algebra.FiniteType κ A]

include κ in
theorem finite_quotient_of_finiteType (Q : Ideal A) [Q.IsMaximal] : Finite (A ⧸ Q) := by
  let : Field (A ⧸ Q) := Ideal.Quotient.field Q
  have : Algebra.FiniteType κ (A ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ Q) (Ideal.Quotient.mkₐ_surjective _ _)
  have := finite_of_finite_type_of_isJacobsonRing κ (A ⧸ Q)
  exact Module.finite_of_finite κ

variable (θ : R →+* A) (hθ : θ.comp (algebraMap (ZMod p) R) = algebraMap (ZMod p) A)
  {M' M : ℕ} (hM' : 1 ≤ M') [Algebra κ (GaloisField p M')]
      [IsScalarTower (ZMod p) κ (GaloisField p M')]
  (hM : Module.finrank κ (GaloisField p M') = M) (hmM : M' = Module.finrank (ZMod p) κ * M)

/-- The value of the Kummer summand at the closed point `Q` of `Spec A`. -/
def qVal (cs : Fin 3 → MulChar (ZMod p) ℂ) (u : Fin 3 → R) (Q : Spec (.of A)) : ℂ :=
  ∏ i, cs i (Algebra.norm (ZMod p)
    (Ideal.Quotient.mk ((Spec.map (CommRingCat.ofHom θ)).base Q).asIdeal (u i)))

omit [Algebra (ZMod p) A] [Algebra (ZMod p) κ] [IsScalarTower (ZMod p) κ A]
  [Algebra.FiniteType κ A] [Finite κ] in
theorem dvd_finrank_kerPt' [Finite (A →ₐ[κ] GaloisField p M')] (ψ : A →ₐ[κ] GaloisField p M') :
    Module.finrank κ (A ⧸ (kerPt' ψ).1.asIdeal) ∣ Module.finrank κ (GaloisField p M') := by
  have h := natCard_kerPt_fibre' (κ := κ) (A := A) (K := GaloisField p M') (kerPt' ψ)
  by_contra hne
  simp only [hne, ↓reduceIte] at h
  have h2 : Nonempty {ψ' : A →ₐ[κ] GaloisField p M' // kerPt' ψ' = kerPt' ψ} := ⟨⟨ψ, rfl⟩⟩
  have := Nat.card_pos (α := {ψ' : A →ₐ[κ] GaloisField p M' // kerPt' ψ' = kerPt' ψ})
  omega

omit [IsScalarTower (ZMod p) κ A] [IsScalarTower (ZMod p) κ (GaloisField p M')] in
include hM' hθ hM hmM in
theorem prod_liftChar_eq_qVal [Finite (A →ₐ[κ] GaloisField p M')] (cs : Fin 3 → MulChar (ZMod p) ℂ)
    (u : Fin 3 → R)
    (ψ : A →ₐ[κ] GaloisField p M') :
    ∏ i, Assembly.liftChar (cs i) M' (ψ (θ (u i))) =
      (qVal θ cs u (kerPt' ψ).1 ^ (Spec.map (CommRingCat.ofHom θ)).residueDegree (kerPt' ψ).1) ^
        (Module.finrank κ (GaloisField p M') / Module.finrank κ (A ⧸ (kerPt' ψ).1.asIdeal)) := by
  set Q := kerPt' ψ with hQdef
  have hmax : Q.1.asIdeal.IsMaximal := ker_algHom_isMaximal ψ
  have := finite_quotient_of_finiteType (κ := κ) Q.1.asIdeal
  set σ : R →+* GaloisField p M' := (ψ : A →+* GaloisField p M').comp θ with hσ
  have hker : RingHom.ker σ = ((Spec.map (CommRingCat.ofHom θ)).base Q.1).asIdeal := by
    ext a; rfl
  have hdeg := residueDegree_specMap_mul θ hθ Q.1 hmax
  have hAQ : Module.finrank (ZMod p) (A ⧸ Q.1.asIdeal) =
      Module.finrank (ZMod p) κ * Module.finrank κ (A ⧸ Q.1.asIdeal) :=
    (Module.finrank_mul_finrank (ZMod p) κ (A ⧸ Q.1.asIdeal)).symm
  have hdvd : Module.finrank κ (A ⧸ Q.1.asIdeal) ∣ M := hM ▸ dvd_finrank_kerPt' ψ
  have hpos : 0 < Module.finrank (ZMod p) (A ⧸ Q.1.asIdeal) := by
    have : Module.Finite (ZMod p) (A ⧸ Q.1.asIdeal) := Module.Finite.of_finite
    let : Field (A ⧸ Q.1.asIdeal) := Ideal.Quotient.field Q.1.asIdeal
    exact Module.finrank_pos
  obtain ⟨c, hc⟩ := hdvd
  have hf : 0 < Module.finrank (ZMod p) (R ⧸ ((Spec.map (CommRingCat.ofHom θ)).base
      Q.1).asIdeal) := by
    rcases Nat.eq_zero_or_pos (Module.finrank (ZMod p)
        (R ⧸ ((Spec.map (CommRingCat.ofHom θ)).base Q.1).asIdeal)) with h0 | h0
    · rw [h0, mul_zero] at hdeg; omega
    · exact h0
  have hexp : M' / Module.finrank (ZMod p) (R ⧸ ((Spec.map (CommRingCat.ofHom θ)).base Q.1).asIdeal)
      =
      (Spec.map (CommRingCat.ofHom θ)).residueDegree Q.1 * c := by
    apply Nat.div_eq_of_eq_mul_left hf
    have h := hdeg.trans hAQ
    rw [hmM, hc]
    calc _ = c * (Module.finrank (ZMod p) κ * Module.finrank κ (A ⧸ Q.1.asIdeal)) := by ring
      _ = _ := by rw [← h]; ring
  have hrw : ∀ i, Assembly.liftChar (cs i) M' (ψ (θ (u i))) = (cs i (Algebra.norm (ZMod p)
      (Ideal.Quotient.mk ((Spec.map (CommRingCat.ofHom θ)).base Q.1).asIdeal (u i)))) ^
        ((Spec.map (CommRingCat.ofHom θ)).residueDegree Q.1 * c) := fun i => by
    rw [← hexp, ← hker]
    exact liftChar_ringHom_galoisField hM' (cs i) σ (u i)
  simp only [hrw]
  have hdpos : 0 < Module.finrank κ (A ⧸ Q.1.asIdeal) := by
    have : Module.Finite κ (A ⧸ Q.1.asIdeal) := Module.Finite.of_finite
    let : Field (A ⧸ Q.1.asIdeal) := Ideal.Quotient.field Q.1.asIdeal
    exact Module.finrank_pos
  rw [Finset.prod_pow, qVal, hM, hc, Nat.mul_div_cancel_left _ hdpos, pow_mul]

omit [IsScalarTower (ZMod p) κ A] [IsScalarTower (ZMod p) κ (GaloisField p M')] in
include hM' hθ hM hmM in
theorem sum_algHom_eq_finsum_qVal (cs : Fin 3 → MulChar (ZMod p) ℂ) (u : Fin 3 → R)
    [Fintype (A →ₐ[κ] GaloisField p M')] :
    ∑ ψ : A →ₐ[κ] GaloisField p M', ∏ i, Assembly.liftChar (cs i) M' (ψ (θ (u i))) =
      ∑ᶠ (Q : closedPoints (Spec (.of A)))
        (_ : Module.finrank κ (A ⧸ Q.1.asIdeal) ∣ M),
        (Module.finrank κ (A ⧸ Q.1.asIdeal) : ℂ) *
          (qVal θ cs u Q.1 ^ (Spec.map (CommRingCat.ofHom θ)).residueDegree Q.1) ^
            (M / Module.finrank κ (A ⧸ Q.1.asIdeal)) := by
  classical
  have hK : Module.finrank κ (GaloisField p M') = M := hM
  rw [← hK]
  rw [← sum_algHom_eq_finsum (κ := κ) (A := A) (K := GaloisField p M')
    (fun Q => (qVal θ cs u Q.1 ^ (Spec.map (CommRingCat.ofHom θ)).residueDegree Q.1) ^
            (Module.finrank κ (GaloisField p M') / Module.finrank κ (A ⧸ Q.1.asIdeal)))]
  exact Finset.sum_congr rfl fun ψ _ => prod_liftChar_eq_qVal θ hθ hM' hM hmM cs u ψ

end QSide

section Main

open DirichletWeylBound.CharSum.Assembly

variable {p : ℕ} [Fact p.Prime] (g : (ZMod p)[X]) (y : lineScheme p g)

/-- The morphism `X'_y ⟶ X'_full`. -/
abbrev fibreHom : (famHom g).fiber y ⟶ fullFam p :=
  (famHom g).fiberι y ≫
    Spec.map (CommRingCat.ofHom (famMap (algebraMap (ZMod p)[X] (lineRing p g))
        (Polynomial.X : (ZMod p)[X])))

/-- The three units `w, w - 1, r w - 1` of `X'_full`. -/
def fullU : Fin 3 → fullRing p := ![fullW, fullW - 1, fullR * fullW - 1]

theorem fibreHom_eq : fibreHom g y = (fibreIso g y).hom ≫ Spec.map
    (CommRingCat.ofHom (fibreTheta g y)) := by
  rw [fibreHom, ← fibreIso_fst, Category.assoc, ← Spec.map_comp]
  rfl

theorem fibreTheta_algebraMap (q : (ZMod p)[X][X]) :
    fibreTheta g y (algebraMap (ZMod p)[X][X] (fullRing p) q) =
      algebraMap (fibreKappa g y)[X] (fibreRing g y)
        (Polynomial.mapRingHom (algebraMap (lineRing p g) (fibreKappa g y))
          (Polynomial.mapRingHom (algebraMap (ZMod p)[X] (lineRing p g)) q)) :=
  (congrArg (famMap (algebraMap (lineRing p g) (fibreKappa g y)) (lineParam g))
    (famMap_algebraMap (K := lineRing p g) (Polynomial.X : (ZMod p)[X]) q)).trans
    (famMap_algebraMap (K := fibreKappa g y) (lineParam g) _)

theorem fibreTheta_fullW : fibreTheta g y (fullW (p := p)) =
    algebraMap (fibreKappa g y)[X] (fibreRing g y) Polynomial.X := by
  rw [fullW, fibreTheta_algebraMap]
  simp

theorem fibreTheta_fullR : fibreTheta g y (fullR (p := p)) =
    algebraMap (fibreKappa g y) (fibreRing g y) (fibreB g y) := by
  rw [fullR, fibreTheta_algebraMap]
  simp [fibreB, algebraMap_C_famRing, lineParam]
  rfl

open DirichletWeylBound.CharSum.CurveEuler in
open Classical in
/-- The sum over `κ`-algebra maps `A → 𝔽_{p^{M'}}` is the sum over the `w`. -/
theorem sum_algHom_eq_sum_w (cs : Fin 3 → MulChar (ZMod p) ℂ) {M' : ℕ}
    [Algebra (fibreKappa g y) (GaloisField p M')]
    [Fintype (fibreRing g y →ₐ[fibreKappa g y] GaloisField p M')] [Fintype (GaloisField p M')] :
    ∑ ψ : fibreRing g y →ₐ[fibreKappa g y] GaloisField p M',
        ∏ i, Assembly.liftChar (cs i) M' (ψ (fibreTheta g y (fullU i))) =
      ∑ w : GaloisField p M', ∏ i, Assembly.liftChar (cs i) M'
        (curveFactor (algebraMap (fibreKappa g y) (GaloisField p M') (fibreB g y)) w i) := by
  rw [← Finset.sum_filter_of_ne (p := fun w : GaloisField p M' =>
    w * (w - 1) * (algebraMap (fibreKappa g y) (GaloisField p M') (fibreB g y) * w - 1) ≠ 0)
    (fun w _ hw => by
      by_contra h
      exact hw (Curve.prod_liftChar_unitFactor_eq_zero cs _ w h)),
    Finset.sum_subtype _ (p := fun w : GaloisField p M' =>
      w * (w - 1) * (algebraMap (fibreKappa g y) (GaloisField p M') (fibreB g y) * w - 1) ≠ 0)
      (fun w => by simp)
      (fun w => ∏ i, Assembly.liftChar (cs i) M'
        (curveFactor (algebraMap (fibreKappa g y) (GaloisField p M') (fibreB g y)) w i))]
  rw [← Equiv.sum_comp (famPointsEquiv (L := GaloisField p M') (fibreB g y))]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  have hW : ψ (fibreTheta g y fullW) = (famPointsEquiv (L := GaloisField p M') (fibreB g y)
      ψ).1 := by
    rw [fibreTheta_fullW]; rfl
  have hR : ψ (fibreTheta g y fullR) = algebraMap (fibreKappa g y) (GaloisField p M')
      (fibreB g y) := by
    rw [fibreTheta_fullR, AlgHom.commutes]
  fin_cases i
  · simp [fullU, curveFactor, hW]
  · simp [fullU, curveFactor, hW]
  · simp [fullU, curveFactor, hW, hR]

/-- The equivalence of closed points induced by the isomorphism `X'_y ≅ Spec A`. -/
def fibreClosedEquiv : closedPoints ((famHom g).fiber y) ≃ closedPoints
    (Spec (.of (fibreRing g y))) :=
  Equiv.subtypeEquiv (Scheme.homeoOfIso (fibreIso g y)).toEquiv fun z => by
    have h := (Scheme.homeoOfIso (fibreIso g y)).isClosed_image (s := {z})
    rw [Set.image_singleton] at h
    exact h.symm

theorem fibreClosedEquiv_apply (z : closedPoints ((famHom g).fiber y)) :
    ((fibreClosedEquiv g y z).1) = (fibreIso g y).hom.base z.1 := rfl

theorem fibreHom_residueDegree (z : (famHom g).fiber y) :
    (fibreHom g y).residueDegree z =
      (Spec.map (CommRingCat.ofHom (fibreTheta g y))).residueDegree
          ((fibreIso g y).hom.base z) := by
  rw [fibreHom_eq, Stacks.Chow.residueDegree_comp, residueDegree_of_isIso' (fibreIso g y).hom z,
      mul_one]

theorem fibreHom_base (z : (famHom g).fiber y) :
    (fibreHom g y).base z =
      (Spec.map (CommRingCat.ofHom (fibreTheta g y))).base ((fibreIso g y).hom.base z) := by
  rw [fibreHom_eq]; rfl

theorem fibre_hθ : (fibreTheta g y).comp (algebraMap (ZMod p) (fullRing p)) =
    algebraMap (ZMod p) (fibreRing g y) :=
  RingHom.ext_zmod _ _

instance fibre_isScalarTower : IsScalarTower (ZMod p) (fibreKappa g y) (fibreRing g y) :=
  IsScalarTower.of_algebraMap_eq fun r =>
    congrFun (congrArg DFunLike.coe
      (RingHom.ext_zmod ((algebraMap (fibreKappa g y) (fibreRing g y)).comp
        (algebraMap (ZMod p) (fibreKappa g y))) (algebraMap (ZMod p) (fibreRing g y)))) r

theorem finsum_prop_congr {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : Prop) (a : R)
    (b : S)
    (hab : P → f a = b) : f (∑ᶠ _ : P, a) = ∑ᶠ _ : P, b := by
  classical
  by_cases hP : P
  · rw [finsum_eq_if, finsum_eq_if]
    simp only [hP, ↓reduceIte, hab hP]
  · rw [finsum_eq_if, finsum_eq_if]
    simp only [hP, ↓reduceIte, map_zero]

theorem prodNorm_congr {R : Type} [CommRing R] [Algebra (ZMod p) R] {P P' : Spec (.of R)}
    (h : P = P')
    (cs : Fin 3 → MulChar (ZMod p) ℂ) (u : Fin 3 → R) :
    ∏ i, cs i (Algebra.norm (ZMod p) (Ideal.Quotient.mk P.asIdeal (u i))) =
      ∏ i, cs i (Algebra.norm (ZMod p) (Ideal.Quotient.mk P'.asIdeal (u i))) := by
  subst h; rfl

set_option maxHeartbeats 800000 in
-- the closed-point/`algHom` bijection elaborates a large `finsum` identity
open Classical in
/-- **Closed-point sum on the fibre = sum over `κ`-algebra maps `A → 𝔽_{p^{M'}}`.** -/
theorem fibre_finsum_eq_sum_algHom {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)
    (cs : Fin 3 → MulChar (ZMod p) ℂ) [Finite (fibreKappa g y)] {M' M : ℕ} (hM' : 1 ≤ M')
    [Algebra (fibreKappa g y) (GaloisField p M')] [IsScalarTower (ZMod p) (fibreKappa g y)
        (GaloisField p M')]
    (hM : Module.finrank (fibreKappa g y) (GaloisField p M') = M)
    (hmM : M' = Module.finrank (ZMod p) (fibreKappa g y) * M)
    (c : closedPoints (fullFam p) → ℚ_[ℓ])
    (hc : ∀ P : closedPoints (fullFam p), ι (c P) =
      ∏ i, cs i (Algebra.norm (ZMod p) (Ideal.Quotient.mk P.1.asIdeal (fullU i))))
    (hcl : ∀ z : closedPoints ((famHom g).fiber y), (fibreHom g y).base z.1 ∈ closedPoints
        (fullFam p))
    [Fintype (fibreRing g y →ₐ[fibreKappa g y] GaloisField p M')] :
    ι (∑ᶠ (z : closedPoints ((famHom g).fiber y))
        (_ : residueDegree ((famHom g).fiberToSpecResidueField y) z.1 ∣ M),
        (residueDegree ((famHom g).fiberToSpecResidueField y) z.1 : ℚ_[ℓ]) *
          (c ⟨(fibreHom g y).base z.1, hcl z⟩ ^ (fibreHom g y).residueDegree z.1) ^
            (M / residueDegree ((famHom g).fiberToSpecResidueField y) z.1)) =
      ∑ ψ : fibreRing g y →ₐ[fibreKappa g y] GaloisField p M',
        ∏ i, Assembly.liftChar (cs i) M' (ψ (fibreTheta g y (fullU i))) := by
  rw [sum_algHom_eq_finsum_qVal (fibreTheta g y) (fibre_hθ g y) hM' hM hmM cs (fullU)]
  set E := fibreClosedEquiv g y with hE
  let G : closedPoints ((famHom g).fiber y) → ℚ_[ℓ] := fun z =>
    ∑ᶠ (_ : residueDegree ((famHom g).fiberToSpecResidueField y) z.1 ∣ M),
        (residueDegree ((famHom g).fiberToSpecResidueField y) z.1 : ℚ_[ℓ]) *
          (c ⟨(fibreHom g y).base z.1, hcl z⟩ ^ (fibreHom g y).residueDegree z.1) ^
            (M / residueDegree ((famHom g).fiberToSpecResidueField y) z.1)
  let Hc : closedPoints (Spec (.of (fibreRing g y))) → ℂ := fun Q =>
    ∑ᶠ (_ : Module.finrank (fibreKappa g y) (fibreRing g y ⧸ Q.1.asIdeal) ∣ M),
        (Module.finrank (fibreKappa g y) (fibreRing g y ⧸ Q.1.asIdeal) : ℂ) *
          (qVal (fibreTheta g y) cs fullU Q.1 ^
            (Spec.map (CommRingCat.ofHom (fibreTheta g y))).residueDegree Q.1) ^
            (M / Module.finrank (fibreKappa g y) (fibreRing g y ⧸ Q.1.asIdeal))
  have hper : ∀ z, ι (G z) = Hc (E z) := by
    intro z
    have hQmax : (E z).1.asIdeal.IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 (E z).2
    have hdeg := fibre_residueDegree_eq g y z.1 hQmax
    have hcv : ι (c ⟨(fibreHom g y).base z.1, hcl z⟩) = qVal (fibreTheta g y) cs fullU (E z).1 := by
      rw [hc]
      exact prodNorm_congr (fibreHom_base g y z.1) cs fullU
    have hdeg' : residueDegree ((famHom g).fiberToSpecResidueField y) z.1 =
        Module.finrank (fibreKappa g y) (fibreRing g y ⧸ (E z).1.asIdeal) := hdeg
    have heD : (fibreHom g y).residueDegree z.1 =
        (Spec.map (CommRingCat.ofHom (fibreTheta g y))).residueDegree (E z).1 :=
      fibreHom_residueDegree g y z.1
    change ι (∑ᶠ (_ : residueDegree ((famHom g).fiberToSpecResidueField y) z.1 ∣ M),
        (residueDegree ((famHom g).fiberToSpecResidueField y) z.1 : ℚ_[ℓ]) *
          (c ⟨(fibreHom g y).base z.1, hcl z⟩ ^ (fibreHom g y).residueDegree z.1) ^
            (M / residueDegree ((famHom g).fiberToSpecResidueField y) z.1)) = Hc (E z)
    rw [hdeg', heD]
    simp only [Hc]
    refine finsum_prop_congr ι _ _ _ fun _ => ?_
    rw [map_mul, map_natCast, map_pow, map_pow, hcv]
  have hfinS : (Function.support G).Finite := by
    refine ((finite_setOf_dvd (κ := fibreKappa g y) (A := fibreRing g y)
      (K := GaloisField p M')).preimage (E.injective.injOn)).subset fun z hz => ?_
    by_contra hnd
    apply hz
    have hQmax : (E z).1.asIdeal.IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 (E z).2
    have hdeg : residueDegree ((famHom g).fiberToSpecResidueField y) z.1 =
        Module.finrank (fibreKappa g y) (fibreRing g y ⧸ (E z).1.asIdeal) :=
      fibre_residueDegree_eq g y z.1 hQmax
    simp only [G]
    rw [finsum_eq_if, ite_eq_right_iff]
    intro h
    rw [hdeg] at h
    exact (hnd (show _ ∣ Module.finrank (fibreKappa g y) (GaloisField p M') from hM ▸ h)).elim
  rw [map_finsum ι hfinS, ← finsum_comp_equiv E (f := Hc)]
  exact finsum_congr hper

end Main

section Sigma

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} {N : ℕ} (x : LinePoint g N)

instance fibrePrime_isMaximal : (fibrePrime g (lineClosed x).1).asIdeal.IsMaximal :=
  asIdeal_linePt_isMaximal x

/-- The identification `R ⧸ 𝔪_y ≃ κ(y)`. -/
def fibreQuotEquiv :
    (lineRing p g ⧸ (fibrePrime g (lineClosed x).1).asIdeal) ≃+* fibreKappa g (lineClosed x).1 :=
  RingEquiv.ofBijective
    (algebraMap (lineRing p g ⧸ (fibrePrime g (lineClosed x).1).asIdeal)
        (fibreKappa g (lineClosed x).1))
    (Ideal.bijective_algebraMap_quotient_residueField (fibrePrime g (lineClosed x).1).asIdeal)

/-- The embedding `κ(y) → 𝔽_{p^N}` of the residue field of `y = lineClosed x` induced by
`lineEval x`. -/
def fibreSigma : fibreKappa g (lineClosed x).1 →+* GaloisField p N :=
  (Ideal.Quotient.lift (fibrePrime g (lineClosed x).1).asIdeal (lineEval x) (fun _ ha => ha)).comp
    (fibreQuotEquiv x).symm.toRingHom

theorem fibreSigma_B : fibreSigma x (fibreB g (lineClosed x).1) = x.1 := by
  have h : fibreB g (lineClosed x).1 = fibreQuotEquiv x (Ideal.Quotient.mk _ (lineParam g)) := rfl
  rw [h]
  change Ideal.Quotient.lift (fibrePrime g (lineClosed x).1).asIdeal (lineEval x) (fun _ ha => ha)
    ((fibreQuotEquiv x).symm (fibreQuotEquiv x (Ideal.Quotient.mk _ (lineParam g)))) = _
  rw [RingEquiv.symm_apply_apply]
  exact lineEval_lineParam x

theorem finite_fibreKappa : Finite (fibreKappa g (lineClosed x).1) :=
  Finite.of_injective (fibreSigma x) (fibreSigma x).injective

theorem finrank_fibreKappa :
    Module.finrank (ZMod p) (fibreKappa g (lineClosed x).1) =
      residueDegree (lineHom p g) (linePt x) := by
  let := Ideal.Quotient.field (RingHom.ker (lineEval x))
  rw [residueDegree_linePt_eq x]
  exact (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl (ZMod p)) (fibreQuotEquiv x)
    (RingHom.ext_zmod _ _)).symm

end Sigma

section OneClause

variable {p : ℕ} [Fact p.Prime]

open scoped Classical in
/-- The fibre sum is invariant under a ring map between `𝔽_{p^N}` and `𝔽_{p^{N'}}`, `N = N'`. -/
theorem fibreSum_ringHom (χ : MulChar (ZMod p) ℂ) {N N' : ℕ} (hN : 1 ≤ N) (hN' : N' = N)
    (σ : GaloisField p N →+* GaloisField p N') (a : GaloisField p N) :
    (haveI : Fintype (GaloisField p N') := Fintype.ofFinite _
     haveI : Fintype (GaloisField p N) := Fintype.ofFinite _
     fibreSum (Assembly.liftChar χ N') (σ a) = fibreSum (Assembly.liftChar χ N) a) := by
  subst hN'
  have hbij : Function.Bijective σ := by
    refine ⟨σ.injective, ?_⟩
    exact (Finite.injective_iff_surjective_of_equiv (Equiv.refl _)).1 σ.injective
  let e : GaloisField p N' ≃+* GaloisField p N' := RingEquiv.ofBijective σ hbij
  let ea : GaloisField p N' ≃ₐ[ZMod p] GaloisField p N' :=
    AlgEquiv.ofRingEquiv (f := e) fun r => congrFun (congrArg DFunLike.coe
      (RingHom.ext_zmod ((e : GaloisField p N' →+* GaloisField p N').comp
          (algebraMap (ZMod p) (GaloisField p N')))
        (algebraMap (ZMod p) (GaloisField p N')))) r
  have hl : ∀ u, Assembly.liftChar χ N' (σ u) = Assembly.liftChar χ N' u := fun u => by
    rw [Sheaf.liftChar_apply_eq_norm χ hN, Sheaf.liftChar_apply_eq_norm χ hN]
    exact congrArg χ (Algebra.norm_eq_of_algEquiv ea u)
  unfold fibreSum
  rw [← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : σ v - 1 = σ (v - 1) := by simp
  have h2 : σ a * σ v - 1 = σ (a * v - 1) := by simp
  have h3 : e.toEquiv v = σ v := rfl
  rw [h3, h1, h2, hl, hl, hl]

end OneClause

end DirichletWeylBound.CharSum
