module

public import StacksFrontier.AlgebraicGeometry.Cube.TheoremOfTheCube
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Seesaw.Local

set_option maxSynthPendingDepth 3

/-!
# The second half of the seesaw principle (scheme level)

Let `k` be algebraically closed, `X` proper geometrically integral over `k` with a rational point
`x`, and `Z` a reduced scheme locally of finite type over `k`.  An invertible module `L` on
`X ×_k Z` which is trivial on every fibre `X × {z}`, `z` a rational point of `Z`, and on the
section `{x} × Z`, is trivial.  (Mumford, *Abelian varieties* §5 Cor. 6, second half.)

The proof follows the gluing of the theorem of the cube (`Cube/TheoremOfTheCube.lean`): the set
of points of `Z` over a neighbourhood of which `L` is trivial is open; it is everything because on
a chart `Spec R` the set of primes with trivial fibre is closed (`isClosed_setOf_isTrivial_fiber`)
and contains all maximal ideals (rational points), hence is everything (`R` Jacobson), and the
local step `exists_basicOpen_isTrivial_of_isTrivial_fibres` applies; finally the local
trivializations glue along the section `x` (`nonempty_iso_unit_of_locally`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Cube

open Openness

theorem nonempty_iso_unit_pullback_pullback_of_fac' {A B C D : Scheme.{u}} (a : A ⟶ B)
    (b : B ⟶ C) (a' : A ⟶ D) (c : D ⟶ C) (hc : a' ≫ c = a ≫ b) (M : C.Modules)
    (hM : Nonempty ((Scheme.Modules.pullback c).obj M ≅ SheafOfModules.unit _)) :
    Nonempty ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj M) ≅
      SheafOfModules.unit _) :=
  nonempty_iso_unit_pullback_pullback _ _ _ (nonempty_iso_unit_of_fac a' c _ hc M hM)

section Seesaw

variable {k : Type u} [Field k] {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) (h : Z ⟶ Spec (.of k))
  (L : (pullback f h).Modules)

/-- The set of points of `Z` over a neighbourhood of which `L` is trivial. -/
def seesawLocus : Set Z :=
  {z | ∃ (W : Scheme.{u}) (t : W ⟶ Z) (_ : IsOpenImmersion t), z ∈ Set.range t ∧
    Nonempty ((Scheme.Modules.pullback (baseMap f h t (t ≫ h) rfl)).obj L ≅
      SheafOfModules.unit _)}

variable {R : Type u} [CommRing R] [Algebra k R] (ψ : Spec (.of R) ⟶ Z) (hψ : ψ ≫ h = φR R)

theorem nonempty_iso_unit_fibre_of_mem_seesawLocus (𝔭 : PrimeSpectrum R)
    (hz : ψ 𝔭 ∈ seesawLocus f h L) :
    Nonempty ((Scheme.Modules.pullback (pullback.fst (pullback.snd f (φR R)) (residueSpec 𝔭))).obj
      ((Scheme.Modules.pullback (baseMap f h ψ _ hψ)).obj L) ≅ SheafOfModules.unit _) := by
  obtain ⟨W, t, ht, hzt, hLt⟩ := hz
  have hr : Set.range (residueSpec 𝔭 ≫ ψ) ⊆ Set.range t := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Hom.comp_apply, SpecMap_residueField_apply]
    exact hzt
  have hL' := nonempty_iso_unit_baseMap_comp f h L
    (IsOpenImmersion.lift t (residueSpec 𝔭 ≫ ψ) hr) t (t ≫ h) rfl (residueSpec 𝔭 ≫ ψ)
    (IsOpenImmersion.lift_fac t (residueSpec 𝔭 ≫ ψ) hr) (residueSpec 𝔭 ≫ ψ ≫ h)
    (by rw [Category.assoc]) hLt
  have e1 : pullback.fst f (φR R) ≫ f = pullback.snd f (φR R) ≫ φR R := pullback.condition
  have e2 : pullback.fst (pullback.snd f (φR R)) (residueSpec 𝔭) ≫ pullback.snd f (φR R) =
      pullback.snd (pullback.snd f (φR R)) (residueSpec 𝔭) ≫ residueSpec 𝔭 := pullback.condition
  refine nonempty_iso_unit_pullback_pullback_of_fac' _ _
    (pullback.lift (pullback.fst (pullback.snd f (φR R)) (residueSpec 𝔭) ≫
      pullback.fst f (φR R)) (pullback.snd (pullback.snd f (φR R)) (residueSpec 𝔭)) ?_)
    _ ?_ L hL'
  · rw [Category.assoc, e1, ← Category.assoc, e2, hψ, Category.assoc]
  · apply pullback.hom_ext
    · simp only [baseMap, pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id]
    · simp only [baseMap, pullback.map, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc]
      exact (congrArg (· ≫ ψ) e2.symm).trans (Category.assoc _ _ _)

theorem mem_seesawLocus_of_basicOpen [IsOpenImmersion ψ] (𝔭 : PrimeSpectrum R) (r : R)
    (hr : r ∉ 𝔭.asIdeal)
    (hL : Nonempty ((Scheme.Modules.pullback
      ((pullback.snd f (φR R)) ⁻¹ᵁ PrimeSpectrum.basicOpen r).ι).obj
      ((Scheme.Modules.pullback (baseMap f h ψ _ hψ)).obj L) ≅ SheafOfModules.unit _)) :
    ψ 𝔭 ∈ seesawLocus f h L := by
  let D : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen r
  let t := D.ι ≫ ψ
  have hmem : 𝔭 ∈ D := hr
  refine ⟨D, t, inferInstance, ⟨⟨𝔭, hmem⟩, rfl⟩, ?_⟩
  let b := baseMap f (φR R) D.ι (t ≫ h) (by rw [Category.assoc, hψ])
  have hrange : Set.range b ⊆ Set.range ((pullback.snd f (φR R)) ⁻¹ᵁ D).ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    show (b ≫ pullback.snd f (φR R)) p ∈ D
    have hb : b ≫ pullback.snd f (φR R) = pullback.snd _ _ ≫ D.ι := by
      simp only [b, baseMap, pullback.map, pullback.lift_snd]
    rw [hb, Scheme.Hom.comp_apply]
    exact (pullback.snd f (t ≫ h) p).2
  refine nonempty_iso_unit_of_fac (IsOpenImmersion.lift _ b hrange) _ _ ?_ L
    (nonempty_iso_unit_of_pullback_pullback _ _ _ rfl L hL)
  rw [← Category.assoc, IsOpenImmersion.lift_fac]
  exact baseMap_comp f h D.ι ψ (φR R) hψ (t ≫ h) (by rw [Category.assoc, hψ])

theorem nonempty_iso_unit_fibre_of_face [IsOpenImmersion ψ] (z₀ : Spec (.of k) ⟶ Z)
    (h0 : z₀ ≫ h = 𝟙 _) (𝔭 : PrimeSpectrum R) (p₀ : Spec (.of k)) (hp : ψ 𝔭 = z₀ p₀)
    (hZ : Nonempty ((Scheme.Modules.pullback
      (pullback.lift (𝟙 X) (f ≫ z₀) (by simp [h0]) : X ⟶ pullback f h)).obj L ≅
      SheafOfModules.unit _)) :
    Nonempty ((Scheme.Modules.pullback (pullback.fst (pullback.snd f (φR R)) (residueSpec 𝔭))).obj
      ((Scheme.Modules.pullback (baseMap f h ψ _ hψ)).obj L) ≅ SheafOfModules.unit _) := by
  have key := residueSpec_comp_eq h ψ hψ z₀ h0 𝔭 p₀ hp
  have e1 : pullback.fst f (φR R) ≫ f = pullback.snd f (φR R) ≫ φR R := pullback.condition
  have e2 : pullback.fst (pullback.snd f (φR R)) (residueSpec 𝔭) ≫ pullback.snd f (φR R) =
      pullback.snd (pullback.snd f (φR R)) (residueSpec 𝔭) ≫ residueSpec 𝔭 := pullback.condition
  refine nonempty_iso_unit_pullback_pullback_of_fac' _ _
    (pullback.fst (pullback.snd f (φR R)) (residueSpec 𝔭) ≫ pullback.fst f (φR R))
    _ ?_ L hZ
  apply pullback.hom_ext
  · simp only [baseMap, pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id]
  · simp only [baseMap, pullback.map, Category.assoc, pullback.lift_snd]
    have e1' : pullback.fst f (φR R) ≫ f ≫ z₀ = pullback.snd f (φR R) ≫ φR R ≫ z₀ := by
      rw [← Category.assoc, e1, Category.assoc]
    rw [e1', ← Category.assoc, e2, Category.assoc, ← key, ← Category.assoc, ← e2,
      Category.assoc]

theorem forall_nonempty_iso_unit_fibre [IsAlgClosed k] [IsProper f] [GeometricallyIntegral f]
    [LocallyOfFiniteType h] [IsNoetherianRing R] [IsOpenImmersion ψ]
    (hL : Stacks.SheafOfModules.IsInvertible (pullback f h).presheaf
      (pullback f h).ringCatIsSheaf L)
    (hfib : ∀ (z : Spec (.of k) ⟶ Z) (hz : z ≫ h = 𝟙 _),
      Nonempty ((Scheme.Modules.pullback
        (pullback.lift (𝟙 X) (f ≫ z) (by rw [Category.assoc, hz]; simp))).obj L ≅
          SheafOfModules.unit _)) (𝔮 : PrimeSpectrum R) :
    Nonempty ((Scheme.Modules.pullback (pullback.fst (pullback.snd f (φR R)) (residueSpec 𝔮))).obj
      ((Scheme.Modules.pullback (baseMap f h ψ _ hψ)).obj L) ≅ SheafOfModules.unit _) := by
  have hinv := isInvertible_pullback_stacks (baseMap f h ψ _ hψ) L hL
  have hS := isClosed_setOf_isTrivial_fiber (k := k) f (R := R) _ hinv
  have hft : LocallyOfFiniteType (φR R : Spec (.of R) ⟶ Spec (.of k)) := by
    rw [← hψ]; infer_instance
  have hfin : Algebra.FiniteType k R := by
    have := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 hft
    exact RingHom.finiteType_algebraMap.1 this
  have hmax : ∀ 𝔪 : PrimeSpectrum R, 𝔪.asIdeal.IsMaximal → 𝔪 ∈ {𝔭 : PrimeSpectrum R |
      Nonempty ((Scheme.Modules.pullback (pullback.fst (pullback.snd f (φR R))
        (residueSpec 𝔭))).obj ((Scheme.Modules.pullback (baseMap f h ψ _ hψ)).obj L) ≅
          SheafOfModules.unit _)} := by
    intro 𝔪 hm
    have hcl : IsClosed {𝔪} := PrimeSpectrum.isClosed_singleton_iff_isMaximal 𝔪 |>.2 hm
    let z' := pointOfClosedPoint (φR R : Spec (.of R) ⟶ Spec (.of k)) 𝔪 hcl
    have hz' : z' ≫ φR R = 𝟙 _ := pointOfClosedPoint_comp (φR R : Spec (.of R) ⟶ Spec (.of k)) 𝔪 hcl
    have h0 : (z' ≫ ψ) ≫ h = 𝟙 _ := by rw [Category.assoc, hψ, hz']
    obtain ⟨p₀⟩ : Nonempty (Spec (.of k)) := inferInstance
    exact nonempty_iso_unit_fibre_of_face f h L ψ hψ (z' ≫ ψ) h0 𝔪 p₀
      (by rw [Scheme.Hom.comp_apply]; exact congrArg ψ (pointOfClosedPoint_apply (φR R : Spec (.of R) ⟶ Spec (.of k)) 𝔪 hcl p₀).symm) (hfib _ h0)
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have huniv : ∀ 𝔮 : PrimeSpectrum R, 𝔮 ∈ {𝔭 : PrimeSpectrum R |
      Nonempty ((Scheme.Modules.pullback (pullback.fst (pullback.snd f (φR R))
        (residueSpec 𝔭))).obj ((Scheme.Modules.pullback (baseMap f h ψ _ hψ)).obj L) ≅
          SheafOfModules.unit _)} := by
    intro 𝔮
    set S := {𝔭 : PrimeSpectrum R |
      Nonempty ((Scheme.Modules.pullback (pullback.fst (pullback.snd f (φR R))
        (residueSpec 𝔭))).obj ((Scheme.Modules.pullback (baseMap f h ψ _ hψ)).obj L) ≅
          SheafOfModules.unit _)} with hSdef
    rw [PrimeSpectrum.isClosed_iff_zeroLocus_ideal] at hS
    obtain ⟨I, hI⟩ := hS
    have hIle : I ≤ Ideal.jacobson ⊥ := by
      rw [Ideal.jacobson, le_sInf_iff]
      intro J ⟨_, hJ⟩
      have := hmax ⟨J, hJ.isPrime⟩ hJ
      rw [hI] at this
      exact this
    have h1 : (⊥ : Ideal R).radical ≤ 𝔮.asIdeal :=
      (Ideal.radical_mono bot_le).trans (by rw [𝔮.isPrime.radical])
    rw [Ideal.radical_eq_jacobson] at h1
    rw [hI]
    exact (hIle.trans h1 : I ≤ 𝔮.asIdeal)
  exact huniv 𝔮

/-- **Seesaw, second half.** -/
theorem nonempty_iso_unit_of_fibres_of_face [IsAlgClosed k]
    [IsProper f] [GeometricallyIntegral f] [IsReduced Z] [LocallyOfFiniteType h]
    (x : Spec (.of k) ⟶ X) (hx : x ≫ f = 𝟙 _)
    (hL : Stacks.SheafOfModules.IsInvertible (pullback f h).presheaf
      (pullback f h).ringCatIsSheaf L)
    (hfib : ∀ (z : Spec (.of k) ⟶ Z) (hz : z ≫ h = 𝟙 _),
      Nonempty ((Scheme.Modules.pullback
        (pullback.lift (𝟙 X) (f ≫ z) (by rw [Category.assoc, hz]; simp))).obj L ≅
          SheafOfModules.unit _))
    (hface : Nonempty ((Scheme.Modules.pullback
        (pullback.lift (h ≫ x) (𝟙 Z) (by simp [hx]))).obj L ≅ SheafOfModules.unit _)) :
    Nonempty (L ≅ SheafOfModules.unit _) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian h
  refine nonempty_iso_unit_of_locally f h L (pullback.lift (h ≫ x) (𝟙 Z) (by simp [hx]))
    (pullback.lift_snd _ _ _) hface fun z => ?_
  have hz : z ∈ seesawLocus f h L := by
    obtain ⟨R, _, _, _, ψ, _, hψ, ⟨𝔭, rfl⟩⟩ := exists_chart h z
    have hred : IsReduced (Spec (.of R)) := isReduced_of_isOpenImmersion ψ
    haveI : _root_.IsReduced R := (affine_isReduced_iff (.of R)).1 hred
    have hfa := forall_nonempty_iso_unit_fibre f h L ψ hψ hL hfib
    obtain ⟨r, hr, hLr⟩ := exists_basicOpen_isTrivial_of_isTrivial_fibres f x hx _
      (isInvertible_pullback_stacks (baseMap f h ψ _ hψ) L hL) hfa 𝔭
    exact mem_seesawLocus_of_basicOpen f h L ψ hψ 𝔭 r hr hLr
  obtain ⟨W, t, ht, hzt, hLt⟩ := hz
  exact ⟨t.opensRange, hzt, nonempty_iso_unit_preimage_of_baseMap f h L t _ rfl hLt⟩

end Seesaw

end AlgebraicGeometry.Cube

end
