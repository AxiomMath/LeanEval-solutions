module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.EtaleHoms
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.FiniteHoms
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.GaloisDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.GaloisSplitting
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.KummerDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.WeilCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeSections

set_option maxSynthPendingDepth 3

/-!
# Galois averaging of points

If `x ∈ J(L')` for a finite Galois `L'/L` satisfies `f x = b^n` with `b ∈ B(L)`, then the product
of the Galois conjugates of `x` descends to `j ∈ J(L)` with `f j = b^(n |G|)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  KLOS.Neron.Spec

universe u

namespace KLOS.AV.PSP

variable {L : Type u} [Field L] {L' : Type u} [Field L'] [Algebra L L']
  (J : Over (Spec (.of L))) [GrpObj J]

/-- the action of `σ ∈ Gal(L'/L)` on `J(L')`. -/
def galAct (σ : L' ≃ₐ[L] L') : PtsAt J (algebraMap L L') →* PtsAt J (algebraMap L L') :=
  PtsAt.map J (σ : L' →+* L') (RingHom.ext fun a => σ.commutes a)

theorem galAct_mul (σ τ : L' ≃ₐ[L] L') (x : PtsAt J (algebraMap L L')) :
    galAct J τ (galAct J σ x) = galAct J (τ * σ) x := by
  unfold galAct
  rw [PtsAt.map_map]
  refine PtsAt.map_congr J ?_ _ _ x
  rfl

theorem galAct_ofSection (σ : L' ≃ₐ[L] L') (s : Sections (A := L) J) :
    galAct J σ (PtsAt.ofSection J (algebraMap L L') s) = PtsAt.ofSection J (algebraMap L L') s :=
  PtsAt.map_ofSection J _ _ s

theorem galAct_comp {J B : Over (Spec (.of L))} [GrpObj J] [GrpObj B] (f : J ⟶ B)
    (σ : L' ≃ₐ[L] L') (x : PtsAt J (algebraMap L L')) :
    galAct B σ (x ≫ f) = galAct J σ x ≫ f := by
  simp [galAct, PtsAt.map]

/-- **Galois averaging.** -/
theorem exists_section_of_galois [IsGalois L L'] [FiniteDimensional L L']
    {J B : Over (Spec (.of L))} [GrpObj J] [GrpObj B] [IsCommMonObj J] [IsCommMonObj B]
    (f : J ⟶ B) [IsMonHom f] (n : ℕ) (b : Sections (A := L) B) (x : PtsAt J (algebraMap L L'))
    (hx : x ≫ f = PtsAt.ofSection B (algebraMap L L') b ^ n) :
    ∃ j : Sections (A := L) J, j ≫ f = b ^ (n * Nat.card (L' ≃ₐ[L] L')) := by
  classical
  letI : Fintype (L' ≃ₐ[L] L') := Fintype.ofFinite _
  set y : PtsAt J (algebraMap L L') := ∏ σ : L' ≃ₐ[L] L', galAct J σ x with hy
  haveI : Algebra.IsSeparable L L' := inferInstance
  haveI := Algebra.FormallyEtale.of_isSeparable L L'
  haveI : Algebra.FinitePresentation L L' := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Algebra.Etale L L' := ⟨‹_›, ‹_›⟩
  obtain ⟨-, hdesc⟩ := Proofs.galois_descent_points J (L' ≃ₐ[L] L') inferInstance
    (fun g a => g.commutes a)
  obtain ⟨j, hj⟩ := hdesc y (by
    intro τ
    have : PtsAt.map J (MulSemiringAction.toRingHom (L' ≃ₐ[L] L') L' τ)
        (RingHom.ext fun a => τ.commutes a) = galAct J τ := rfl
    rw [this, hy, map_prod]
    simp_rw [galAct_mul]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun σ => rfl))
  have hinj := (Proofs.galois_descent_points B (L' ≃ₐ[L] L') (IsGaloisGroup.of_isGalois L L')
    (fun g a => g.commutes a)).1
  refine ⟨j, hinj ?_⟩
  have hfy : y ≫ f = PtsAt.ofSection B (algebraMap L L') b ^ (n * Nat.card (L' ≃ₐ[L] L')) := by
    let φ : PtsAt J (algebraMap L L') →* PtsAt B (algebraMap L L') :=
      { toFun := fun x => x ≫ f
        map_one' := by simp [Hom.one_def]
        map_mul' := fun a b => comp_mul_of_isMonHom f a b }
    have : y ≫ f = φ y := rfl
    rw [this, hy, map_prod]
    have h2 : ∀ σ : L' ≃ₐ[L] L', φ (galAct J σ x) = PtsAt.ofSection B (algebraMap L L') b ^ n := by
      intro σ
      show galAct J σ x ≫ f = _
      rw [← galAct_comp, hx, map_pow, galAct_ofSection]
    simp_rw [h2]
    rw [Finset.prod_const, Finset.card_univ, ← pow_mul, Fintype.card_eq_nat_card, mul_comm]
  have hcomp : PtsAt.ofSection B (algebraMap L L') (j ≫ f) =
      PtsAt.ofSection J (algebraMap L L') j ≫ f := by
    simp [PtsAt.ofSection, ← Category.assoc]
  rw [hcomp, hj, hfy, map_pow]

def isTerminal_mk_id : IsTerminal
    (Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id L))) : Over (Spec (CommRingCat.of L))) := by
  have e : Spec.map (CommRingCat.ofHom (RingHom.id L)) = 𝟙 (Spec (CommRingCat.of L)) :=
    Spec.map_id _
  rw [e]
  exact Over.mkIdTerminal

/-- the unit object is `Spec L` over `Spec L`. -/
def unitIso : 𝟙_ (Over (Spec (CommRingCat.of L))) ≅
    Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id L))) :=
  CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso isTerminal_mk_id

theorem toUnit_unitIso (ψ : L →+* L') :
    CartesianMonoidalCategory.toUnit
        (Over.mk (Spec.map (CommRingCat.ofHom ψ)) : Over (Spec (CommRingCat.of L))) ≫
      unitIso.hom = ptsHom (ψ := RingHom.id L) ψ (RingHom.comp_id _) :=
  isTerminal_mk_id.hom_ext _ _

theorem ofSection_unitIso {B : Over (Spec (.of L))} [GrpObj B] (b : PtsAt B (RingHom.id L)) :
    PtsAt.ofSection B (algebraMap L L') (unitIso.hom ≫ b) =
      PtsAt.map B (algebraMap L L') (RingHom.comp_id _) b := by
  simp only [PtsAt.ofSection, PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← Category.assoc, toUnit_unitIso]

attribute [local instance] CategoryTheory.Hom.group in
theorem comp_pow_of_iso {C : Type*} [Category C] [CartesianMonoidalCategory C] {Y Y' : C}
    (i : Y ≅ Y') {B : C} [GrpObj B] (s : Y' ⟶ B) (k : ℕ) :
    i.hom ≫ s ^ k = (i.hom ≫ s) ^ k :=
  map_pow (KLOS.Descent.precompIsoEquiv i B) s k

/-- **Galois averaging**, for `PtsAt _ (RingHom.id L)`. -/
theorem exists_pts_of_galois [IsGalois L L'] [FiniteDimensional L L']
    {J B : Over (Spec (.of L))} [GrpObj J] [GrpObj B] [IsCommMonObj J] [IsCommMonObj B]
    (f : J ⟶ B) [IsMonHom f] (n : ℕ) (b : PtsAt B (RingHom.id L))
    (x : PtsAt J (algebraMap L L'))
    (hx : x ≫ f = PtsAt.map B (algebraMap L L') (RingHom.comp_id _) b ^ n) :
    ∃ j : PtsAt J (RingHom.id L), j ≫ f = b ^ (n * Nat.card (L' ≃ₐ[L] L')) := by
  obtain ⟨j, hj⟩ := exists_section_of_galois f n (unitIso.hom ≫ b) x (by
    rw [hx, ofSection_unitIso])
  refine ⟨unitIso.inv ≫ j, ?_⟩
  rw [Category.assoc, hj]
  have := comp_pow_of_iso (unitIso (L := L)).symm (unitIso.hom ≫ b) (n * Nat.card (L' ≃ₐ[L] L'))
  rw [Iso.symm_hom] at this
  rw [this, Iso.inv_hom_id_assoc]

end KLOS.AV.PSP

end
