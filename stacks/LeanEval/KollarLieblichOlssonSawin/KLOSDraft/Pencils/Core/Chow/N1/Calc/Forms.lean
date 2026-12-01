module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian

set_option maxSynthPendingDepth 3

/-!
# Forms on `X_A` for a closed immersion `ι : X ↪ ℙ^m_k`

Given `ι : X ⟶ ℙ^m_k` with `f = ι ≫ (structure morphism)`, the base change `X_A = X ×_k Spec A`
maps to `ℙ^m_A = Proj A[x₀..x_m]` (`jA`, from the cartesian square of Stacks); a point `w ∈ X_A`
gives a homogeneous prime `ptA w ⊆ A[x]`.  A form `F ∈ A[x]` *vanishes at* `w` if `F ∈ ptA w`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology

universe u

namespace KLOS.Chow.N1.Calc

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}

/-- `ℙ^m_A`. -/
abbrev PS (m : ℕ) (A : Type u) [CommRing A] : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A)

/-- The forms of degree `t` over `A`. -/
abbrev Poly (m : ℕ) (A : Type u) [CommRing A] := MvPolynomial (Fin (m + 1)) A

/-- The morphism `X_A ⟶ ℙ^m_A` induced by `ι` (cartesian square of Stacks). -/
def jA (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m) (A : Type u) [CommRing A]
    [Algebra k A] : XA f A ⟶ PS m A :=
  (isPullback_projModelToSpec k A m (algebraMap k A)).lift (pullback.snd f (specOver k A))
    (pullback.fst f (specOver k A) ≫ ι) (by
      rw [Category.assoc, ← hf]
      exact (pullback.condition (f := f) (g := specOver k A)).symm)

/-- The homogeneous prime of `A[x]` attached to `w ∈ X_A`. -/
def ptA (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m) (A : Type u) [CommRing A]
    [Algebra k A] (w : XA f A) : Ideal (Poly m A) :=
  ((jA ι hf A).base w).asHomogeneousIdeal.toIdeal

/-- The degree-`t` forms over `k`. -/
abbrev Vt (m t : ℕ) (k : Type u) [Field k] : Submodule k (Poly m k) :=
  MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k t

instance (m t : ℕ) (k : Type u) [Field k] : FiniteDimensional k (Vt m t k) :=
  Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin (m + 1)) k t)

/-- The degree-`t` forms vanishing on `X` (in every point `ι x`). -/
def Jt (ι : X ⟶ PS m k) (t : ℕ) : Submodule k (Vt m t k) where
  carrier := {F | ∀ x : X, (F : Poly m k) ∈ ((ι.base x).asHomogeneousIdeal.toIdeal)}
  zero_mem' := fun x => Ideal.zero_mem _
  add_mem' := fun {a b} ha hb x => Ideal.add_mem _ (ha x) (hb x)
  smul_mem' := fun c a ha x => by
    have := Ideal.mul_mem_left ((ι.base x).asHomogeneousIdeal.toIdeal) (MvPolynomial.C c) (ha x)
    simpa [MvPolynomial.smul_eq_C_mul] using this

/-- A chosen complement `W_t` of `J_t(X)` in the degree-`t` forms. -/
def Wt (ι : X ⟶ PS m k) (t : ℕ) : Submodule k (Vt m t k) :=
  Classical.choose (Submodule.exists_isCompl (Jt ι t))

theorem isCompl_Wt (ι : X ⟶ PS m k) (t : ℕ) : IsCompl (Jt ι t) (Wt ι t) :=
  Classical.choose_spec (Submodule.exists_isCompl (Jt ι t))

/-- `M = dim W_t`. -/
def Mt (ι : X ⟶ PS m k) (t : ℕ) : ℕ := Module.finrank k (Wt ι t)

/-- The basis `w_1..w_M` of `W_t`. -/
def bW (ι : X ⟶ PS m k) (t : ℕ) : Module.Basis (Fin (Mt ι t)) k (Wt ι t) :=
  Module.finBasis k (Wt ι t)

/-- The form `Σ c_i w_i ∈ A[x]` attached to a row `c ∈ A^M`. -/
def formOf (ι : X ⟶ PS m k) (t : ℕ) (A : Type u) [CommRing A] [Algebra k A]
    (c : Fin (Mt ι t) → A) : Poly m A :=
  ∑ i, MvPolynomial.C (c i) * MvPolynomial.map (algebraMap k A) (((bW ι t i : Wt ι t) : Vt m t k) : Poly m k)

/-- The vanishing locus of the form `F_c` on `X_A`. -/
def Bs (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m) (t : ℕ) (A : Type u) [CommRing A]
    [Algebra k A] (c : Fin (Mt ι t) → A) : Set (XA f A) :=
  {w | formOf ι t A c ∈ ptA ι hf A w}

theorem projModelMap_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (g : A →+* B) (h : B →+* C) :
    projModelMap m (h.comp g) = projModelMap m h ≫ projModelMap m g := by
  unfold projModelMap
  have : polyGradedMap (Fin (m + 1)) (h.comp g) =
      (polyGradedMap (Fin (m + 1)) h).comp (polyGradedMap (Fin (m + 1)) g) := by
    refine GradedRingHom.ext fun x => ?_
    exact (MvPolynomial.map_map g h x).symm
  have e := Proj.map_comp (polyGradedMap (Fin (m + 1)) g) (polyGradedMap (Fin (m + 1)) h)
    (irrelevant_le_map_polyGradedMap (Fin (m + 1)) g)
    (irrelevant_le_map_polyGradedMap (Fin (m + 1)) h)
  rw [← e]
  congr 1

theorem projModelMap_base_apply {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B)
    (p : PS m B) :
    ((projModelMap m g).base p).asHomogeneousIdeal.toIdeal =
      p.asHomogeneousIdeal.toIdeal.comap (MvPolynomial.map g) := rfl

/-- (naturality of `jA`) -/
theorem jA_natural (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m) {A B : Type u}
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) :
    jA ι hf B ≫ projModelMap m φ.toRingHom = xmap f φ ≫ jA ι hf A := by
  refine (isPullback_projModelToSpec k A m (algebraMap k A)).hom_ext ?_ ?_
  · simp only [Category.assoc, projModelMap_comp_projModelToSpec]
    unfold jA
    rw [(isPullback_projModelToSpec k B m (algebraMap k B)).lift_fst_assoc,
      (isPullback_projModelToSpec k A m (algebraMap k A)).lift_fst]
    simp [xmap]
  · simp only [Category.assoc]
    unfold jA
    rw [← projModelMap_comp]
    have hc : φ.toRingHom.comp (algebraMap k A) = algebraMap k B := φ.comp_algebraMap
    rw [hc, (isPullback_projModelToSpec k B m (algebraMap k B)).lift_snd,
      (isPullback_projModelToSpec k A m (algebraMap k A)).lift_snd]
    simp [xmap]

/-- (naturality on primes) -/
theorem ptA_map (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m) {A B : Type u}
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (w : XA f B) :
    ptA ι hf A (xmap f φ w) = (ptA ι hf B w).comap (MvPolynomial.map φ.toRingHom) := by
  have h := congrArg (fun g => (g.base w).asHomogeneousIdeal.toIdeal) (jA_natural ι hf φ)
  exact h.symm

/-- The vanishing locus of a form is closed. -/
theorem isClosed_Bs (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m) (t : ℕ) (A : Type u)
    [CommRing A] [Algebra k A] (c : Fin (Mt ι t) → A) : IsClosed (Bs ι hf t A c) := by
  have h1 := ProjectiveSpectrum.isClosed_zeroLocus
    (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) {formOf ι t A c}
  have e : Bs ι hf t A c = (jA ι hf A).base ⁻¹' ProjectiveSpectrum.zeroLocus
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) {formOf ι t A c} := by
    ext w
    change formOf ι t A c ∈ ptA ι hf A w ↔ (jA ι hf A).base w ∈ ProjectiveSpectrum.zeroLocus
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) {formOf ι t A c}
    refine Iff.trans ?_ (ProjectiveSpectrum.mem_zeroLocus _ _ _).symm
    rw [Set.singleton_subset_iff]
    rfl
  rw [e]
  exact h1.preimage (jA ι hf A).base.hom.continuous

theorem formOf_zero (ι : X ⟶ PS m k) (t : ℕ) (A : Type u) [CommRing A] [Algebra k A] :
    formOf ι t A 0 = 0 := by simp [formOf]

theorem formOf_add (ι : X ⟶ PS m k) (t : ℕ) (A : Type u) [CommRing A] [Algebra k A]
    (c c' : Fin (Mt ι t) → A) : formOf ι t A (c + c') = formOf ι t A c + formOf ι t A c' := by
  simp [formOf, ← Finset.sum_add_distrib, add_mul]

theorem formOf_smul (ι : X ⟶ PS m k) (t : ℕ) (A : Type u) [CommRing A] [Algebra k A]
    (a : A) (c : Fin (Mt ι t) → A) :
    formOf ι t A (a • c) = MvPolynomial.C a * formOf ι t A c := by
  simp [formOf, Finset.mul_sum, mul_assoc]

theorem formOf_map (ι : X ⟶ PS m k) (t : ℕ) {A B : Type u} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (c : Fin (Mt ι t) → A) :
    formOf ι t B (fun i => φ (c i)) = MvPolynomial.map φ.toRingHom (formOf ι t A c) := by
  simp only [formOf, map_sum, map_mul, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.map_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [φ.comp_algebraMap]

/-- The prime of `ι x` is the contraction of the prime of any point of `X_A` over `x`. -/
theorem ptA_comap_algebraMap (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m) (A : Type u)
    [CommRing A] [Algebra k A] (w : XA f A) :
    (ptA ι hf A w).comap (MvPolynomial.map (algebraMap k A)) =
      (ι.base (pullback.fst f (specOver k A) w)).asHomogeneousIdeal.toIdeal := by
  have h : jA ι hf A ≫ projModelMap m (algebraMap k A) = pullback.fst f (specOver k A) ≫ ι :=
    (isPullback_projModelToSpec k A m (algebraMap k A)).lift_snd _ _ _
  have h2 := congrArg (fun g => (g.base w).asHomogeneousIdeal.toIdeal) h
  exact h2

end KLOS.Chow.N1.Calc

end
