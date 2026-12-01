module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.Etale.AffineInstances
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldExtensionPointTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Frobenius

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# `E`-valued points of an affine scheme of finite type over a finite field

For a finitely generated algebra `A` over a finite field `k` and a finite extension `E/k` of
degree `d`, the `k`-algebra maps `A → E` correspond to pairs `(x, σ)` of a point `x` of `Spec A`
and a `k`-embedding `σ : κ(x) → E`, with `φ = σ ∘ (A → κ(x))`.  Consequently a sum over
`A →ₐ[k] E` of a function depending only on `x` is `∑_{deg x ∣ d} deg x · (…)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.ArtinSchreier

universe u

namespace ChowlaDraft

section

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A]
  (E : Type u) [Field E] [Algebra k E]

/-- A morphism `Spec E ⟶ Spec A` over `Spec k` corresponds to a ring map `A → E` that restricts to
the structure map `k → E` on `k`. -/
theorem preimage_comp_algebraMap_field (g : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of A))
    (h : g ≫ specStructureMap k A = Spec.map (CommRingCat.ofHom (algebraMap k E))) (c : k) :
    (Spec.preimage g).hom (algebraMap k A c) = algebraMap k E c := by
  have h2 : g = Spec.map (Spec.preimage g) := (Spec.map_preimage _).symm
  change g ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = _ at h
  rw [h2, ← Spec.map_comp] at h
  have h4 := Spec.map_injective h
  have := congrArg (fun φ => φ.hom c) h4
  simpa using this

/-- `E`-valued points of `Spec A` over `k` are `k`-algebra maps `A → E`. -/
def fieldValuedPointsEquivAlgHom :
    fieldValuedPoints (specStructureMap k A) E ≃ (A →ₐ[k] E) where
  toFun g :=
    { (Spec.preimage g.1).hom with
      commutes' := fun c => preimage_comp_algebraMap_field k A E g.1 g.2 c }
  invFun φ := ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = _
    rw [← Spec.map_comp]
    congr 1
    ext c
    exact φ.commutes c⟩
  left_inv g := by
    apply Subtype.ext
    exact Spec.map_preimage _
  right_inv φ := by
    refine AlgHom.ext fun a => ?_
    show (Spec.preimage (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom a = φ a
    rw [Spec.preimage_map]
    rfl

/-- `k`-algebra maps `A → E` are pairs `(x, σ)`, `σ : κ(x) → E` a `k`-embedding. -/
def algHomEquivSigma :
    (A →ₐ[k] E) ≃ Σ x : Spec (CommRingCat.of A), residueEmbeddings (specStructureMap k A) E x :=
  (fieldValuedPointsEquivAlgHom k A E).symm.trans (fieldValuedPointsEquiv (specStructureMap k A) E)

/-- The `k`-algebra map attached to a pair `(x, σ)` sends `a` to `σ` applied to the residue of `a`
at `x`. -/
theorem algHomEquivSigma_symm_apply (x : Spec (CommRingCat.of A))
    (σ : residueEmbeddings (specStructureMap k A) E x) (a : A) :
    (algHomEquivSigma k A E).symm ⟨x, σ⟩ a = σ.1.hom (residueRingHom A x a) := by
  have h : ((fieldValuedPointsEquiv (specStructureMap k A) E).symm ⟨x, σ⟩).1 =
      Spec.map σ.1 ≫ (Spec (CommRingCat.of A)).fromSpecResidueField x := rfl
  show (Spec.preimage ((fieldValuedPointsEquiv (specStructureMap k A) E).symm ⟨x, σ⟩).1).hom a = _
  rw [h]
  have : Spec.preimage (Spec.map σ.1 ≫ (Spec (CommRingCat.of A)).fromSpecResidueField x) =
      Spec.preimage ((Spec (CommRingCat.of A)).fromSpecResidueField x) ≫ σ.1 := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage]
  rw [this]
  rfl

variable [Finite k] [Algebra.FiniteType k A] [Finite E]

/-- **Sum over `E`-points by closed points**: a function `F` of `φ : A →ₐ[k] E` which depends only
on the point `ker φ` (through `c`) sums to `∑_{deg x ∣ [E:k]} deg x • c x`. -/
theorem sum_algHom_eq_finsum {M : Type*} [AddCommMonoid M] [Fintype (A →ₐ[k] E)]
    (c : Spec (CommRingCat.of A) → M) (F : (A →ₐ[k] E) → M)
    (hF : ∀ (x : Spec (CommRingCat.of A)) (σ : residueEmbeddings (specStructureMap k A) E x),
      F ((algHomEquivSigma k A E).symm ⟨x, σ⟩) = c x) :
    ∑ φ : A →ₐ[k] E, F φ =
      ∑ᶠ (x : closedPoints (Spec (CommRingCat.of A)))
        (_ : residueDegree (specStructureMap k A) x.1 ∣ Module.finrank k E),
        residueDegree (specStructureMap k A) x.1 • c x.1 := by
  classical
  set f := specStructureMap k A
  set n := Module.finrank k E
  have hpos : 0 < n := Module.finrank_pos
  set S := (closedPointsDegreeLE f n).filter (fun x => residueDegree f x.1 ∣ n)
  have hmem : ∀ (x : Spec (CommRingCat.of A)) (σ : residueEmbeddings f E x),
      ∃ h : IsClosed ({x} : Set (Spec (CommRingCat.of A))), (⟨x, h⟩ : closedPoints _) ∈ S := by
    intro x σ
    obtain ⟨hc, hd⟩ := isClosed_and_dvd_of_residueEmbeddings f E x σ
    refine ⟨hc, Finset.mem_filter.2 ⟨?_, hd⟩⟩
    simp only [closedPointsDegreeLE, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact Nat.le_of_dvd hpos hd
  let e : (Σ x : Spec (CommRingCat.of A), residueEmbeddings f E x) ≃
      Σ y : S, residueEmbeddings f E y.1.1 :=
    { toFun := fun c => ⟨⟨⟨c.1, (hmem c.1 c.2).1⟩, (hmem c.1 c.2).2⟩, c.2⟩
      invFun := fun c => ⟨c.1.1.1, c.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hS : ∀ y : S, residueDegree f y.1.1 ∣ n := fun y => (Finset.mem_filter.1 y.2).2
  have hfin : ∀ y : S, Finite (residueEmbeddings f E y.1.1) := by
    intro y
    refine Nat.finite_of_card_ne_zero ?_
    rw [natCard_residueEmbeddings, if_pos (hS y)]
    intro h0
    have := hS y
    rw [h0, zero_dvd_iff] at this
    lia
  let : ∀ y : S, Fintype (residueEmbeddings f E y.1.1) := fun y => @Fintype.ofFinite _ (hfin y)
  rw [← Equiv.sum_comp ((algHomEquivSigma k A E).trans e).symm F, Fintype.sum_sigma]
  have hy : ∀ y : S, ∑ σ : residueEmbeddings f E y.1.1,
      F (((algHomEquivSigma k A E).trans e).symm ⟨y, σ⟩) =
      residueDegree f y.1.1 • c y.1.1 := by
    intro y
    have h1 : ∀ σ : residueEmbeddings f E y.1.1,
        F (((algHomEquivSigma k A E).trans e).symm ⟨y, σ⟩) = c y.1.1 := fun σ => hF y.1.1 σ
    simp only [h1]
    rw [Finset.sum_const, Finset.card_univ,
      Fintype.card_eq_nat_card, natCard_residueEmbeddings, if_pos (hS y)]
  rw [Finset.sum_congr rfl (fun y _ => hy y)]
  refine Eq.trans ?_ (finsum_cond_eq_sum_of_cond_iff (t := S)
    (fun x : closedPoints (Spec (CommRingCat.of A)) => residueDegree f x.1 • c x.1) fun {x} _ => ?_).symm
  · exact Finset.sum_coe_sort S (fun y : closedPoints (Spec (CommRingCat.of A)) => residueDegree f y.1 • c y.1)
  · rw [Finset.mem_filter]
    simp only [closedPointsDegreeLE, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun hx => ⟨Nat.le_of_dvd hpos hx, hx⟩, And.right⟩

end

section Away

variable {k : Type u} [Field k] {t : ℕ} (G : MvPolynomial (Fin t) k) (E : Type u) [Field E]
  [Algebra k E]

/-- `k`-algebra maps `k[x_1..x_t][1/G] → E` are the points `v ∈ E^t` with `G(v) ≠ 0`. -/
def algHomAwayEquivField :
    (Localization.Away G →ₐ[k] E) ≃ {v : Fin t → E // MvPolynomial.aeval v G ≠ 0} where
  toFun φ := ⟨fun i => φ (algebraMap (MvPolynomial (Fin t) k) (Localization.Away G)
      (MvPolynomial.X i)), by
    have h : (φ.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin t) k) (Localization.Away G))) =
        MvPolynomial.aeval (fun i => φ (algebraMap (MvPolynomial (Fin t) k) (Localization.Away G)
          (MvPolynomial.X i))) :=
      MvPolynomial.algHom_ext fun i => by simp
    have h2 : MvPolynomial.aeval (fun i => φ (algebraMap (MvPolynomial (Fin t) k)
        (Localization.Away G) (MvPolynomial.X i))) G =
        φ (algebraMap (MvPolynomial (Fin t) k) (Localization.Away G) G) := by
      have := congrArg (fun ψ => ψ G) h
      simpa using this.symm
    rw [h2]
    exact (isUnit_iff_ne_zero.1 ((IsLocalization.Away.algebraMap_isUnit G).map φ))⟩
  invFun v := IsLocalization.Away.liftAlgHom (S := Localization.Away G) G
    (f := MvPolynomial.aeval v.1) (by simpa using isUnit_iff_ne_zero.2 v.2)
  left_inv φ := by
    refine IsLocalization.algHom_ext (Submonoid.powers G) (MvPolynomial.algHom_ext fun i => ?_)
    simp
    exact (IsLocalization.Away.lift_eq G _ (MvPolynomial.X i)).trans (by simp; rfl)
  right_inv v := by
    refine Subtype.ext (funext fun i => ?_)
    simp

/-- Evaluating `G` at the point `v ∈ E^t` attached to `φ` recovers `φ (G)`. -/
theorem algHomAwayEquivField_apply_algebraMap (φ : Localization.Away G →ₐ[k] E) :
    MvPolynomial.aeval (algHomAwayEquivField G E φ).1 G =
      φ (algebraMap (MvPolynomial (Fin t) k) (Localization.Away G) G) := by
  have h : (φ.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin t) k) (Localization.Away G))) =
      MvPolynomial.aeval (algHomAwayEquivField G E φ).1 :=
    MvPolynomial.algHom_ext fun i => by simp [algHomAwayEquivField]
  have := congrArg (fun ψ => ψ G) h
  simpa using this.symm

end Away

end ChowlaDraft
