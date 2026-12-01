module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.BaseChangeLinear
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.PtAPullback
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.ExtendPrime
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.ExtendHomogeneous

set_option maxSynthPendingDepth 3

/-!
# Vanishing forms of a closed irreducible subset, and algebraic closed base change

`Van ι hf t Ω Γ` is the `Ω`-space of degree-`t` forms of `Ω[x]` vanishing at all points of
`Γ ⊆ X_Ω`.  The two geometric inputs of `calculus_idealBaseChange` are

* `preimage_irreducible` : an irreducible closed subset of `X_Ω` has irreducible preimage in
  `X_{Ω'}` (`Ω ⊆ Ω'` algebraically closed fields);
* `van_baseChange` : the space of forms vanishing on the preimage is the `Ω'`-span of the forms
  vanishing on `Γ`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology

universe u

namespace KLOS.Chow.N1.Calc.BaseChange

open KLOS.Chow.N1.Calc

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}

/-- The degree-`t` forms over `Ω` vanishing at every point of `Γ ⊆ X_Ω`. -/
def Van (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m) (t : ℕ) (Ω : Type u) [Field Ω]
    [Algebra k Ω] (Γ : Set (XA f Ω)) : Submodule Ω (Poly m Ω) where
  carrier := {F | F ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) Ω t ∧
    ∀ w ∈ Γ, F ∈ ptA ι hf Ω w}
  zero_mem' := ⟨Submodule.zero_mem _, fun w _ => Ideal.zero_mem _⟩
  add_mem' := fun {a b} ha hb =>
    ⟨Submodule.add_mem _ ha.1 hb.1, fun w hw => Ideal.add_mem _ (ha.2 w hw) (hb.2 w hw)⟩
  smul_mem' := fun a F hF =>
    ⟨Submodule.smul_mem _ a hF.1, fun w hw => by
      rw [MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ (hF.2 w hw)⟩

theorem mem_Van {ι : X ⟶ PS m k} {hf : f = ι ≫ projModelToSpec k m} {t : ℕ} {Ω : Type u}
    [Field Ω] [Algebra k Ω] {Γ : Set (XA f Ω)} {F : Poly m Ω} :
    F ∈ Van ι hf t Ω Γ ↔ F.IsHomogeneous t ∧ ∀ w ∈ Γ, F ∈ ptA ι hf Ω w := by
  rw [← MvPolynomial.mem_homogeneousSubmodule]; rfl

/-- **(D1)** An irreducible subset of `X_Ω` has irreducible preimage in `X_{Ω'}`
(`Ω ⊆ Ω'` algebraically closed): irreducible varieties over an algebraically closed field are
geometrically irreducible (Stacks, Tag 038F / 0364). -/
theorem preimage_irreducible
    (Ω Ω' : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra k Ω']
    [IsAlgClosed Ω'] (τ : Ω →ₐ[k] Ω') {Γ : Set (XA f Ω)} (hirr : IsIrreducible Γ) :
    IsIrreducible (xmap f τ ⁻¹' Γ) :=
  isIrreducible_preimage_xmap Ω Ω' τ hirr

/-- The vanishing locus of a form is closed. -/
theorem isClosed_mem_ptA (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m) (A : Type u)
    [CommRing A] [Algebra k A] (F : Poly m A) : IsClosed {w : XA f A | F ∈ ptA ι hf A w} := by
  have h1 := ProjectiveSpectrum.isClosed_zeroLocus
    (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) {F}
  have e : {w : XA f A | F ∈ ptA ι hf A w} = (jA ι hf A).base ⁻¹' ProjectiveSpectrum.zeroLocus
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) {F} := by
    ext w
    change F ∈ ptA ι hf A w ↔ (jA ι hf A).base w ∈ ProjectiveSpectrum.zeroLocus
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) {F}
    refine Iff.trans ?_ (ProjectiveSpectrum.mem_zeroLocus _ _ _).symm
    rw [Set.singleton_subset_iff]
    rfl
  rw [e]
  exact h1.preimage (jA ι hf A).base.hom.continuous

/-- The homogeneous ideal `ptA γ` is homogeneous: all components of its elements lie in it. -/
theorem ptA_homogeneous (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m) (A : Type u)
    [CommRing A] [Algebra k A] (w : XA f A) (p : Poly m A) (hp : p ∈ ptA ι hf A w) (s : ℕ) :
    MvPolynomial.homogeneousComponent s p ∈ ptA ι hf A w := by
  have := ((jA ι hf A).base w).asHomogeneousIdeal.isHomogeneous s hp
  have e : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) p s :
      MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A s) : Poly m A) =
      MvPolynomial.homogeneousComponent s p := MvPolynomial.decomposition.decompose'_apply p s
  exact e ▸ this

/-- The prime of the extension is the extension of the prime, at a suitable point of `X_{Ω'}`. -/
theorem exists_ext_point (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m)
    (Ω Ω' : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra k Ω']
    (τ : Ω →ₐ[k] Ω') (γ : XA f Ω) :
    ∃ w' : XA f Ω', xmap f τ w' = γ ∧
      ptA ι hf Ω' w' = (ptA ι hf Ω γ).map (MvPolynomial.map τ.toRingHom) := by
  letI : Algebra Ω Ω' := τ.toRingHom.toAlgebra
  set P := ptA ι hf Ω γ with hP
  haveI hPp : P.IsPrime := ((jA ι hf Ω).base γ).isPrime
  set Q := P.map (MvPolynomial.map (algebraMap Ω Ω')) with hQ
  have hQp : Q.IsPrime := map_isPrime Ω Ω' P
  have hQc : Q.comap (MvPolynomial.map (algebraMap Ω Ω')) = P := map_comap Ω Ω' P
  have hPh : ∀ p ∈ P, ∀ s, MvPolynomial.homogeneousComponent s p ∈ P :=
    fun p hp s => ptA_homogeneous ι hf Ω γ p hp s
  have hUs : ∀ s, (Us (algebraMap Ω Ω') P s : Set (Poly m Ω')) ⊆ Q := by
    intro s F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hF
      exact Ideal.mem_map_of_mem _ hp
    | zero => exact Ideal.zero_mem _
    | add x y _ _ hx hy => exact Ideal.add_mem _ hx hy
    | smul a x _ hx =>
      rw [MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ hx
  have hQh : Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) Ω') := by
    intro i r hr
    have e : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) Ω') r i :
        MvPolynomial.homogeneousSubmodule (Fin (m + 1)) Ω' i) : Poly m Ω') =
        MvPolynomial.homogeneousComponent i r := MvPolynomial.decomposition.decompose'_apply r i
    rw [e]
    exact hUs i (hc_mem_Us (algebraMap Ω Ω') P hPh hr i)
  have hrel : ¬ HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) Ω')
      ≤ (⟨Q, hQh⟩ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) Ω')) := by
    intro hle
    apply ((jA ι hf Ω).base γ).not_irrelevant_le
    intro x hx
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hx
    have hmx : MvPolynomial.map (algebraMap Ω Ω') x ∈ HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) Ω') := by
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      have e1 : ((GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) Ω') 0)
          (MvPolynomial.map (algebraMap Ω Ω') x) : Poly m Ω') =
          MvPolynomial.homogeneousComponent 0 (MvPolynomial.map (algebraMap Ω Ω') x) :=
        MvPolynomial.decomposition.decompose'_apply _ 0
      have e2 : ((GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) Ω) 0) x :
          Poly m Ω) = MvPolynomial.homogeneousComponent 0 x :=
        MvPolynomial.decomposition.decompose'_apply _ 0
      rw [hx] at e2
      rw [e1, hc_map, ← e2]
      simp
    have := hle hmx
    have h2 : x ∈ Q.comap (MvPolynomial.map (algebraMap Ω Ω')) := this
    rw [hQc] at h2
    exact h2
  let q : PS m Ω' := ProjectiveSpectrum.mk ⟨Q, hQh⟩ hQp hrel
  have hq : (projModelMap m τ.toRingHom).base q = (jA ι hf Ω).base γ := by
    apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.ext
    rw [projModelMap_base_apply]
    exact hQc
  obtain ⟨w', h1, h2⟩ := exists_point_over ι hf τ γ q hq
  refine ⟨w', h1, ?_⟩
  unfold ptA
  rw [h2]
  rfl

/-- **(D2)** The forms of degree `t` vanishing on the preimage `Γ_{Ω'}` of an irreducible closed
`Γ ⊆ X_Ω` are the `Ω'`-span of (the image of) those vanishing on `Γ`. -/
theorem van_baseChange (ι : X ⟶ PS m k)
    (hf : f = ι ≫ projModelToSpec k m) (t : ℕ)
    (Ω Ω' : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra k Ω']
    [IsAlgClosed Ω'] (τ : Ω →ₐ[k] Ω') {Γ : Set (XA f Ω)} (hirr : IsIrreducible Γ)
    (hcl : IsClosed Γ) :
    Van ι hf t Ω' (xmap f τ ⁻¹' Γ) =
      Submodule.span Ω' ((fun F : Poly m Ω => MvPolynomial.map τ.toRingHom F) ''
        (Van ι hf t Ω Γ : Set (Poly m Ω))) := by
  obtain ⟨γ, hγ⟩ := QuasiSober.sober hirr hcl
  have hγΓ : γ ∈ Γ := hγ.mem
  obtain ⟨w', hw'1, hw'2⟩ := exists_ext_point ι hf Ω Ω' τ γ
  have hVan : ∀ F : Poly m Ω, F.IsHomogeneous t → F ∈ ptA ι hf Ω γ → F ∈ Van ι hf t Ω Γ := by
    intro F hF hFp
    refine mem_Van.2 ⟨hF, fun w hw => ?_⟩
    have hsub : closure {γ} ⊆ {w : XA f Ω | F ∈ ptA ι hf Ω w} :=
      closure_minimal (Set.singleton_subset_iff.2 hFp) (isClosed_mem_ptA ι hf Ω F)
    rw [hγ.def] at hsub
    exact hsub hw
  apply le_antisymm
  · intro F' hF'
    obtain ⟨hhom, hvan⟩ := mem_Van.1 hF'
    have hw'mem : w' ∈ xmap f τ ⁻¹' Γ := by
      rw [Set.mem_preimage, hw'1]; exact hγΓ
    have hQ : F' ∈ (ptA ι hf Ω γ).map (MvPolynomial.map τ.toRingHom) := by
      rw [← hw'2]; exact hvan w' hw'mem
    have hPh : ∀ p ∈ ptA ι hf Ω γ, ∀ s, MvPolynomial.homogeneousComponent s p ∈ ptA ι hf Ω γ :=
      fun p hp s => ptA_homogeneous ι hf Ω γ p hp s
    have h1 := hc_mem_Us τ.toRingHom (ptA ι hf Ω γ) hPh hQ t
    rw [MvPolynomial.homogeneousComponent_of_mem (by exact (MvPolynomial.mem_homogeneousSubmodule _ _).2 hhom),
      if_pos rfl] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨p, ⟨hp, hph⟩, rfl⟩
    exact ⟨p, hVan p hph hp, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨hhom, hvan⟩ := mem_Van.1 hF
    refine mem_Van.2 ⟨hhom.map _, fun w' hw' => ?_⟩
    have := hvan _ hw'
    rw [ptA_map] at this
    exact this


end KLOS.Chow.N1.Calc.BaseChange

end
