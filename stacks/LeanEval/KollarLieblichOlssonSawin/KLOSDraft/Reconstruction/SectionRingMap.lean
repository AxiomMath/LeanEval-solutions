module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingDef

set_option maxSynthPendingDepth 3

/-!
# Graded isomorphisms of section rings, and the induced isomorphisms of `Proj` (KLOS N4.2.7)

`KLOS.GradedIsoData V W` is a multiplicative family of additive bijections `V m ≃ W m`; it induces a
graded ring isomorphism `SecRing V ≃+* SecRing W` and an isomorphism `Proj (secGrade V) ≅ Proj
(secGrade W)` matching the basic opens `D₊(a T^m)` and `D₊(γ_m(a) T^m)`.
-/

@[expose] public noncomputable section

open Polynomial DirectSum AlgebraicGeometry CategoryTheory

namespace KLOS

universe u

variable {K : Type u} [CommRing K] {K' : Type u} [CommRing K'] {V : ℕ → AddSubgroup K}
  {W : ℕ → AddSubgroup K'} [GradedFamily V] [GradedFamily W]

variable (V W) in
/-- A multiplicative family of additive bijections `V m ≃ W m`. -/
structure GradedIsoData where
  toFun : ∀ m, V m →+ W m
  bijective : ∀ m, Function.Bijective (toFun m)
  map_one : ((toFun 0 ⟨1, GradedFamily.one_mem⟩ : W 0) : K') = 1
  map_mul : ∀ (i j : ℕ) (a : V i) (b : V j),
    ((toFun (i + j) ⟨a.1 * b.1, GradedFamily.mul_mem a.2 b.2⟩ : W (i + j)) : K') =
      (toFun i a : K') * (toFun j b : K')

namespace GradedIsoData

variable (d : GradedIsoData V W)

/-- The inverse of the `m`-th component. -/
def inv (d : GradedIsoData V W) (m : ℕ) : W m →+ V m :=
  ((AddEquiv.ofBijective (d.toFun m) (d.bijective m)).symm : W m ≃+ V m).toAddMonoidHom

@[simp] theorem inv_toFun (m : ℕ) (a : V m) : d.inv m (d.toFun m a) = a :=
  (AddEquiv.ofBijective (d.toFun m) (d.bijective m)).symm_apply_apply a

@[simp] theorem toFun_inv (m : ℕ) (b : W m) : d.toFun m (d.inv m b) = b :=
  (AddEquiv.ofBijective (d.toFun m) (d.bijective m)).apply_symm_apply b

/-- The inverse family. -/
def symm (d : GradedIsoData V W) : GradedIsoData W V where
  toFun := d.inv
  bijective m := (AddEquiv.ofBijective (d.toFun m) (d.bijective m)).symm.bijective
  map_one := by
    have h : d.toFun 0 ⟨1, GradedFamily.one_mem⟩ = ⟨1, GradedFamily.one_mem⟩ :=
      Subtype.ext d.map_one
    have := d.inv_toFun 0 ⟨1, GradedFamily.one_mem⟩
    rw [h] at this
    rw [this]
  map_mul i j a b := by
    obtain ⟨a', rfl⟩ := (d.bijective i).2 a
    obtain ⟨b', rfl⟩ := (d.bijective j).2 b
    have h := d.map_mul i j a' b'
    have key : d.inv (i + j)
        ⟨(d.toFun i a' : K') * (d.toFun j b' : K'), GradedFamily.mul_mem (d.toFun i a').2
          (d.toFun j b').2⟩ = ⟨a'.1 * b'.1, GradedFamily.mul_mem a'.2 b'.2⟩ := by
      have e : (⟨(d.toFun i a' : K') * (d.toFun j b' : K'), GradedFamily.mul_mem (d.toFun i a').2
          (d.toFun j b').2⟩ : W (i + j)) =
          d.toFun (i + j) ⟨a'.1 * b'.1, GradedFamily.mul_mem a'.2 b'.2⟩ := Subtype.ext h.symm
      rw [e, d.inv_toFun]
    rw [d.inv_toFun, d.inv_toFun]
    rw [key]

theorem map_mul' (d : GradedIsoData V W) (i j n : ℕ) (h : i + j = n) (a : V i) (b : V j)
    (hab : a.1 * b.1 ∈ V n) :
    ((d.toFun n ⟨a.1 * b.1, hab⟩ : W n) : K') = (d.toFun i a : K') * (d.toFun j b : K') := by
  subst h; exact d.map_mul i j a b

/-- The coefficientwise image of an element of the section ring. -/
def mapPoly (d : GradedIsoData V W) (p : SecRing V) : K'[X] :=
  Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset p.1.support
    (fun n => (d.toFun n ⟨p.1.coeff n, p.2 n⟩ : K'))
    (fun n hn => by
      by_contra h
      have h0 : p.1.coeff n = 0 := by simpa using h
      apply hn
      have : (⟨p.1.coeff n, p.2 n⟩ : V n) = 0 := Subtype.ext h0
      rw [this, map_zero]; rfl))

theorem coeff_mapPoly (p : SecRing V) (n : ℕ) :
    (d.mapPoly p).coeff n = (d.toFun n ⟨p.1.coeff n, p.2 n⟩ : K') := by
  simp [mapPoly, Polynomial.coeff_ofFinsupp]

theorem mapPoly_mem (p : SecRing V) : d.mapPoly p ∈ SecRing W := fun n => by
  rw [coeff_mapPoly]; exact (d.toFun n _).2

/-- The ring homomorphism `SecRing V →+* SecRing W` induced by a graded isomorphism datum. -/
def ringHom (d : GradedIsoData V W) : SecRing V →+* SecRing W where
  toFun p := ⟨d.mapPoly p, d.mapPoly_mem p⟩
  map_one' := by
    apply Subtype.ext
    apply Polynomial.ext
    intro n
    show (d.mapPoly 1).coeff n = (1 : K'[X]).coeff n
    rw [coeff_mapPoly]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using d.map_one
    · have : (⟨(1 : SecRing V).1.coeff n, (1 : SecRing V).2 n⟩ : V n) = 0 :=
        Subtype.ext (by simp [coeff_one, hn.ne'])
      rw [this, map_zero]; simp [coeff_one, hn.ne']
  map_mul' p q := by
    apply Subtype.ext
    apply Polynomial.ext
    intro n
    show (d.mapPoly (p * q)).coeff n = (d.mapPoly p * d.mapPoly q).coeff n
    rw [coeff_mapPoly, coeff_mul]
    have hm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n, (p.1.coeff x.1 * q.1.coeff x.2) ∈ V n := fun x hx => by
      have := GradedFamily.mul_mem (p.2 x.1) (q.2 x.2)
      rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hx] at this
    have h1 : (⟨(p * q).1.coeff n, (p * q).2 n⟩ : V n) =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).attach, (⟨p.1.coeff x.1.1 * q.1.coeff x.1.2, hm x.1 x.2⟩ : V n) := by
      apply Subtype.ext
      simp only [AddSubgroup.val_finset_sum]
      rw [Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n) (fun x => p.1.coeff x.1 * q.1.coeff x.2)]
      exact coeff_mul _ _ _
    rw [h1, map_sum]
    simp only [AddSubgroup.val_finset_sum]
    rw [← Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n)
      (fun x => (d.mapPoly p).coeff x.1 * (d.mapPoly q).coeff x.2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_mapPoly, coeff_mapPoly]
    exact map_mul' d x.1.1 x.1.2 n (Finset.HasAntidiagonal.mem_antidiagonal.mp x.2)
      ⟨p.1.coeff x.1.1, p.2 _⟩ ⟨q.1.coeff x.1.2, q.2 _⟩ _
  map_zero' := by
    apply Subtype.ext
    apply Polynomial.ext
    intro n
    show (d.mapPoly 0).coeff n = (0 : K'[X]).coeff n
    rw [coeff_mapPoly]
    have : (⟨(0 : SecRing V).1.coeff n, (0 : SecRing V).2 n⟩ : V n) = 0 := Subtype.ext (by simp)
    rw [this, map_zero]; simp
  map_add' p q := by
    apply Subtype.ext
    apply Polynomial.ext
    intro n
    show (d.mapPoly (p + q)).coeff n = (d.mapPoly p + d.mapPoly q).coeff n
    rw [coeff_mapPoly, coeff_add, coeff_mapPoly, coeff_mapPoly]
    have : (⟨(p + q).1.coeff n, (p + q).2 n⟩ : V n) = ⟨p.1.coeff n, p.2 n⟩ + ⟨q.1.coeff n, q.2 n⟩ :=
      Subtype.ext (by simp)
    rw [this, map_add]; rfl

theorem ringHom_coeff (d : GradedIsoData V W) (p : SecRing V) (n : ℕ) :
    ((d.ringHom p : SecRing W) : K'[X]).coeff n = (d.toFun n ⟨p.1.coeff n, p.2 n⟩ : K') :=
  coeff_mapPoly d p n

theorem ringHom_mem (d : GradedIsoData V W) {m : ℕ} {p : SecRing V} (hp : p ∈ secGrade V m) :
    d.ringHom p ∈ secGrade W m := by
  intro n hn
  rw [ringHom_coeff]
  have : (⟨p.1.coeff n, p.2 n⟩ : V n) = 0 := Subtype.ext (hp n hn)
  rw [this, map_zero]; rfl

/-- The graded ring homomorphism. -/
def gradedHom (d : GradedIsoData V W) : secGrade V →+*ᵍ secGrade W where
  toRingHom := d.ringHom
  map_mem := fun {_ _} hx => d.ringHom_mem hx

theorem symm_ringHom_ringHom (d : GradedIsoData V W) (p : SecRing V) :
    d.symm.ringHom (d.ringHom p) = p := by
  apply Subtype.ext
  apply Polynomial.ext
  intro n
  rw [ringHom_coeff]
  have h : (⟨(d.ringHom p).1.coeff n, (d.ringHom p).2 n⟩ : W n) = d.toFun n ⟨p.1.coeff n, p.2 n⟩ :=
    Subtype.ext (ringHom_coeff d p n)
  show (d.inv n ⟨_, _⟩ : K) = _
  rw [h, d.inv_toFun]

theorem ringHom_symm_ringHom (d : GradedIsoData V W) (q : SecRing W) :
    d.ringHom (d.symm.ringHom q) = q := by
  apply Subtype.ext
  apply Polynomial.ext
  intro n
  rw [ringHom_coeff]
  have h : (⟨(d.symm.ringHom q).1.coeff n, (d.symm.ringHom q).2 n⟩ : V n) =
      d.inv n ⟨q.1.coeff n, q.2 n⟩ := Subtype.ext (ringHom_coeff d.symm q n)
  rw [h, d.toFun_inv]

end GradedIsoData

end KLOS

namespace AlgebraicGeometry.Proj

open KLOS HomogeneousIdeal

theorem irrelevant_le_map_of_inverse {A B σ τ : Type*} [CommRing A] [CommRing B] [SetLike σ A]
    [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ}
    [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜) (h : ∀ x, f (g x) = x) :
    (ℬ₊) ≤ HomogeneousIdeal.map f (𝒜₊) := by
  intro x hx
  have hg : g x ∈ 𝒜₊ := by
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hx ⊢
    simp only [GradedRing.proj_apply] at hx ⊢
    rw [← GradedRingHom.map_directSumDecompose, hx, map_zero]
  have : x = f (g x) := (h x).symm
  show x ∈ Ideal.map f (𝒜₊).toIdeal
  rw [this]
  exact Ideal.mem_map_of_mem _ hg

end AlgebraicGeometry.Proj


namespace KLOS

open AlgebraicGeometry CategoryTheory HomogeneousIdeal

universe u

variable {K : Type u} [CommRing K] {K' : Type u} [CommRing K'] {V : ℕ → AddSubgroup K}
  {W : ℕ → AddSubgroup K'} [GradedFamily V] [GradedFamily W]

variable (d : GradedIsoData V W)

theorem gradedHom_symm_gradedHom (x : SecRing V) : d.symm.gradedHom (d.gradedHom x) = x :=
  d.symm_ringHom_ringHom x

theorem gradedHom_gradedHom_symm (y : SecRing W) : d.gradedHom (d.symm.gradedHom y) = y :=
  d.ringHom_symm_ringHom y

/-- The morphism `Proj (secGrade V) ⟶ Proj (secGrade W)` induced by the inverse graded hom. -/
def GradedIsoData.projHom : Proj (secGrade V) ⟶ Proj (secGrade W) :=
  Proj.map d.symm.gradedHom
    (Proj.irrelevant_le_map_of_inverse d.symm.gradedHom d.gradedHom (gradedHom_symm_gradedHom d))

/-- The inverse morphism. -/
def GradedIsoData.projInv : Proj (secGrade W) ⟶ Proj (secGrade V) :=
  Proj.map d.gradedHom
    (Proj.irrelevant_le_map_of_inverse d.gradedHom d.symm.gradedHom (gradedHom_gradedHom_symm d))

/-- A graded isomorphism of section rings induces an isomorphism of `Proj`. -/
def GradedIsoData.projIso : Proj (secGrade V) ≅ Proj (secGrade W) where
  hom := d.projHom
  inv := d.projInv
  hom_inv_id := by
    unfold GradedIsoData.projHom GradedIsoData.projInv
    rw [← Proj.map_comp]
    have : d.symm.gradedHom.comp d.gradedHom = GradedRingHom.id _ :=
      GradedRingHom.ext fun x => gradedHom_symm_gradedHom d x
    convert Proj.map_id (𝒜 := secGrade V) using 2
  inv_hom_id := by
    unfold GradedIsoData.projHom GradedIsoData.projInv
    rw [← Proj.map_comp]
    have : d.gradedHom.comp d.symm.gradedHom = GradedRingHom.id _ :=
      GradedRingHom.ext fun x => gradedHom_gradedHom_symm d x
    convert Proj.map_id (𝒜 := secGrade W) using 2

theorem GradedIsoData.projHom_preimage_basicOpen (s : SecRing V) :
    d.projHom ⁻¹ᵁ Proj.basicOpen (secGrade W) (d.ringHom s) = Proj.basicOpen (secGrade V) s := by
  unfold GradedIsoData.projHom
  rw [Proj.map_preimage_basicOpen]
  exact congrArg _ (d.symm_ringHom_ringHom s)

end KLOS

end
