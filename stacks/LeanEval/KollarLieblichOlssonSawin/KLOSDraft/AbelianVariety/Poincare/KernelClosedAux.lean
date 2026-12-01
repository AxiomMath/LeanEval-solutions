module

public import StacksFrontier.AlgebraicGeometry.Cube.TheoremOfTheCube

set_option maxSynthPendingDepth 3

/-!
# The seesaw locus of a line bundle on `X ×_k Z`, scheme-level

For `f : X ⟶ Spec k`, `h : Z ⟶ Spec k` and an invertible module `Λ` on `X ×_k Z` we define the
set of points `z` of `Z` such that `Λ` is trivial on the fibre over `z`, tested on every affine
chart `Spec R ⟶ Z`, and show it is closed when `f` is proper and geometrically integral
(`isClosed_kernelLocus`), and that at a rational point `z₀` it records triviality of `Λ|_{X × z₀}`
(`mem_kernelLocus_iff`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Cube
  AlgebraicGeometry.Cube.Openness

universe u

namespace KLOS.AV.Seesaw

variable {k : Type u} [Field k] {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) (h : Z ⟶ Spec (.of k))
  (Λ : (pullback f h).Modules)

/-- Triviality of `Λ` on the fibre over the prime `𝔭` of the chart `ψ : Spec R ⟶ Z`. -/
def ChartTriv {R : Type u} [CommRing R] [Algebra k R] (ψ : Spec (.of R) ⟶ Z)
    (hψ : ψ ≫ h = φR R) (𝔭 : PrimeSpectrum R) : Prop :=
  Nonempty ((Scheme.Modules.pullback (pullback.fst (pullback.snd f (φR R)) (residueSpec 𝔭))).obj
    ((Scheme.Modules.pullback (baseMap f h ψ _ hψ)).obj Λ) ≅ SheafOfModules.unit _)

/-- The points of `Z` over which `Λ` is trivial on the fibre, tested on all affine charts. -/
def kernelLocus : Set Z :=
  {z | ∀ (R : Type u) (_ : CommRing R) (_ : IsNoetherianRing R) (_ : Algebra k R)
    (ψ : Spec (.of R) ⟶ Z) (_ : IsOpenImmersion ψ) (hψ : ψ ≫ h = φR R) (𝔭 : PrimeSpectrum R),
      ψ 𝔭 = z → ChartTriv f h Λ ψ hψ 𝔭}

theorem isClosed_kernelLocus [IsProper f] [GeometricallyIntegral f] [IsLocallyNoetherian Z]
    (hΛ : Stacks.SheafOfModules.IsInvertible (pullback f h).presheaf
      (pullback f h).ringCatIsSheaf Λ) :
    IsClosed (kernelLocus f h Λ) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  have hz' : ¬ ∀ (R : Type u) (_ : CommRing R) (_ : IsNoetherianRing R) (_ : Algebra k R)
    (ψ : Spec (.of R) ⟶ Z) (_ : IsOpenImmersion ψ) (hψ : ψ ≫ h = φR R) (𝔭 : PrimeSpectrum R),
      ψ 𝔭 = z → ChartTriv f h Λ ψ hψ 𝔭 := hz
  push Not at hz'
  obtain ⟨R, i1, i2, i3, ψ, i4, hψ, 𝔭, hp, hnt⟩ := hz'
  let S := {𝔮 : PrimeSpectrum R | ChartTriv f h Λ ψ hψ 𝔮}
  have hS : IsClosed S := isClosed_setOf_isTrivial_fiber f
    ((Scheme.Modules.pullback (baseMap f h ψ _ hψ)).obj Λ)
    (isInvertible_pullback_stacks (baseMap f h ψ _ hψ) Λ hΛ)
  refine ⟨ψ '' Sᶜ, ?_, ψ.isOpenEmbedding.isOpenMap _ hS.isOpen_compl, ⟨𝔭, ?_, hp⟩⟩
  · rintro _ ⟨𝔮, h𝔮, rfl⟩ h𝔮T
    exact h𝔮 (h𝔮T R i1 i2 i3 ψ i4 hψ 𝔮 rfl)
  · exact hnt

/-- The face `X × z₀ ⟶ X ×_k Z`, `x ↦ (x, z₀)`. -/
abbrev face (z₀ : Spec (.of k) ⟶ Z) (h0 : z₀ ≫ h = 𝟙 _) : X ⟶ pullback f h :=
  pullback.lift (𝟙 X) (f ≫ z₀) (by simp [h0])

section Rational

variable {h} {R : Type u} [CommRing R] [Algebra k R] (ψ : Spec (.of R) ⟶ Z) [IsOpenImmersion ψ]
  (hψ : ψ ≫ h = φR R) (z₀ : Spec (.of k) ⟶ Z) (h0 : z₀ ≫ h = 𝟙 _) (𝔭 : PrimeSpectrum R)
  (p₀ : Spec (.of k)) (hp : ψ 𝔭 = z₀ p₀)

include hψ h0 hp in
/-- A rational point of an affine chart lifts through the residue field of its prime. -/
theorem exists_section_residue :
    ∃ (z₀' : Spec (.of k) ⟶ Spec (.of R)) (s : Spec (.of k) ⟶ Spec (.of 𝔭.asIdeal.ResidueField)),
      s ≫ residueSpec 𝔭 = z₀' ∧ z₀' ≫ ψ = z₀ ∧ z₀' ≫ φR R = 𝟙 _ := by
  have hr : Set.range z₀ ⊆ Set.range ψ := by
    rintro _ ⟨p, rfl⟩
    have hpp : p = p₀ := Subsingleton.elim _ _
    rw [hpp, ← hp]
    exact ⟨𝔭, rfl⟩
  let z₀' := IsOpenImmersion.lift ψ z₀ hr
  have hz₀ : z₀' ≫ ψ = z₀ := IsOpenImmersion.lift_fac ψ z₀ hr
  let φ₀ := Spec.preimage z₀'
  have hφ₀ : Spec.map φ₀ = z₀' := Spec.map_preimage z₀'
  have hsec : CommRingCat.ofHom (algebraMap k R) ≫ φ₀ = 𝟙 _ := by
    apply Spec.map_injective
    have hψ' : Spec.map (CommRingCat.ofHom (algebraMap k R)) = ψ ≫ h := hψ.symm
    rw [Spec.map_comp, hφ₀, Spec.map_id, hψ', ← Category.assoc, hz₀, h0]
  have hker : RingHom.ker φ₀.hom = 𝔭.asIdeal := by
    have h1 : ψ (z₀' p₀) = ψ 𝔭 := by
      rw [← Scheme.Hom.comp_apply, hz₀, hp]
    have h2 : z₀' p₀ = 𝔭 := ψ.isOpenEmbedding.injective h1
    rw [← hφ₀, Spec.map_apply] at h2
    have hp0 : p₀.asIdeal = ⊥ := @Ideal.eq_bot_of_prime _ _ p₀.asIdeal p₀.isPrime
    have h3 := congrArg PrimeSpectrum.asIdeal h2
    change Ideal.comap φ₀.hom p₀.asIdeal = 𝔭.asIdeal at h3
    rw [hp0, ← RingHom.ker_eq_comap_bot] at h3
    exact h3
  have hf₁ : 𝔭.asIdeal ≤ RingHom.ker φ₀.hom := le_of_eq hker.symm
  have hf₂ : 𝔭.asIdeal.primeCompl ≤ (IsUnit.submonoid k).comap φ₀.hom := by
    intro r hr
    have : φ₀.hom r ≠ 0 := fun h0 => hr (hker ▸ h0)
    exact isUnit_iff_ne_zero.mpr this
  let lft : 𝔭.asIdeal.ResidueField →+* k := Ideal.ResidueField.lift 𝔭.asIdeal φ₀.hom hf₁ hf₂
  refine ⟨z₀', Spec.map (CommRingCat.ofHom lft), ?_, hz₀, ?_⟩
  · rw [← hφ₀, ← Spec.map_comp]
    refine congrArg Spec.map ?_
    ext a
    exact Ideal.ResidueField.lift_algebraMap 𝔭.asIdeal φ₀.hom hf₁ hf₂ a
  · rw [← hψ, ← Category.assoc, hz₀, h0]

include hψ h0 hp in
/-- Triviality of `Λ` on the face `X × z₀` gives triviality on the fibre over the prime of `z₀`. -/
theorem chartTriv_of_face
    (hface : Nonempty ((Scheme.Modules.pullback (face f h z₀ h0)).obj Λ ≅
      SheafOfModules.unit _)) :
    ChartTriv f h Λ ψ hψ 𝔭 := by
  have key := residueSpec_comp_eq h ψ hψ z₀ h0 𝔭 p₀ hp
  have e1 : pullback.fst f (φR R) ≫ f = pullback.snd f (φR R) ≫ φR R := pullback.condition
  have e2 : pullback.fst (pullback.snd f (φR R)) (residueSpec 𝔭) ≫ pullback.snd f (φR R) =
      pullback.snd (pullback.snd f (φR R)) (residueSpec 𝔭) ≫ residueSpec 𝔭 :=
    pullback.condition
  refine nonempty_iso_unit_pullback_pullback _ _ _ ?_
  refine nonempty_iso_unit_of_fac
    (pullback.fst (pullback.snd f (φR R)) (residueSpec 𝔭) ≫ pullback.fst f (φR R))
    (face f h z₀ h0) _ ?_ Λ hface
  apply pullback.hom_ext
  · simp only [baseMap, pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id]
  · simp only [baseMap, pullback.map, Category.assoc, pullback.lift_snd]
    have e3 : pullback.fst (pullback.snd f (φR R)) (residueSpec 𝔭) ≫
        pullback.fst f (φR R) ≫ f ≫ z₀ =
        pullback.fst (pullback.snd f (φR R)) (residueSpec 𝔭) ≫ pullback.snd f (φR R) ≫ ψ := by
      calc _ = pullback.fst (pullback.snd f (φR R)) (residueSpec 𝔭) ≫
            (pullback.fst f (φR R) ≫ f) ≫ z₀ := by simp
        _ = (pullback.fst (pullback.snd f (φR R)) (residueSpec 𝔭) ≫ pullback.snd f (φR R)) ≫
            φR R ≫ z₀ := by rw [e1]; simp
        _ = pullback.snd (pullback.snd f (φR R)) (residueSpec 𝔭) ≫ residueSpec 𝔭 ≫ ψ := by
            rw [e2, key]; simp
        _ = _ := by rw [← Category.assoc, ← e2]; simp
    simpa only [Category.assoc] using e3

include hψ h0 hp in
/-- Conversely, triviality on the fibre over the prime of `z₀` gives triviality on `X × z₀`. -/
theorem face_of_chartTriv (hch : ChartTriv f h Λ ψ hψ 𝔭) :
    Nonempty ((Scheme.Modules.pullback (face f h z₀ h0)).obj Λ ≅ SheafOfModules.unit _) := by
  obtain ⟨z₀', s, hs, hz₀, hz₀R⟩ := exists_section_residue ψ hψ z₀ h0 𝔭 p₀ hp
  obtain ⟨τ₁, hτ₁f, hτ₁s⟩ : ∃ τ₁ : X ⟶ pullback f (φR R),
      τ₁ ≫ pullback.fst f (φR R) = 𝟙 X ∧ τ₁ ≫ pullback.snd f (φR R) = f ≫ z₀' :=
    ⟨pullback.lift (𝟙 X) (f ≫ z₀') (by simp [hz₀R]), pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
  obtain ⟨τ, hτf, -⟩ : ∃ τ : X ⟶ pullback (pullback.snd f (φR R)) (residueSpec 𝔭),
      τ ≫ pullback.fst _ _ = τ₁ ∧ τ ≫ pullback.snd _ _ = f ≫ s :=
    ⟨pullback.lift τ₁ (f ≫ s) (by rw [hτ₁s, Category.assoc, hs]), pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
  have hB₁ : baseMap f h ψ _ hψ ≫ pullback.fst f h = pullback.fst f (φR R) := by
    simp only [baseMap, pullback.map]
    rw [pullback.lift_fst, Category.comp_id]
  have hB₂ : baseMap f h ψ _ hψ ≫ pullback.snd f h = pullback.snd f (φR R) ≫ ψ := by
    simp only [baseMap, pullback.map]
    rw [pullback.lift_snd]
  have hτ : τ ≫ (pullback.fst (pullback.snd f (φR R)) (residueSpec 𝔭) ≫
      baseMap f h ψ _ hψ) = face f h z₀ h0 := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hB₁, ← Category.assoc, hτf, hτ₁f]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, Category.assoc, hB₂]
      simp only [← Category.assoc]
      rw [hτf]
      simp only [Category.assoc]
      rw [← Category.assoc τ₁, hτ₁s, Category.assoc, hz₀]
      exact (pullback.lift_snd _ _ _).symm
  exact nonempty_iso_unit_of_fac τ _ _ hτ Λ
    (nonempty_iso_unit_of_pullback_pullback _ _ _ rfl Λ hch)

end Rational

/-- At a rational point `z₀ p₀`, membership in the seesaw locus means that `Λ` is trivial on the
face `X × z₀`. -/
theorem mem_kernelLocus_iff [IsLocallyNoetherian Z] (z₀ : Spec (.of k) ⟶ Z)
    (h0 : z₀ ≫ h = 𝟙 _) (p₀ : Spec (.of k)) :
    z₀ p₀ ∈ kernelLocus f h Λ ↔
      Nonempty ((Scheme.Modules.pullback (face f h z₀ h0)).obj Λ ≅ SheafOfModules.unit _) := by
  constructor
  · intro hmem
    obtain ⟨R, i1, i2, i3, ψ, i4, hψ, hz⟩ := exists_chart h (z₀ p₀)
    obtain ⟨𝔭, hp⟩ := hz
    exact face_of_chartTriv f Λ ψ hψ z₀ h0 𝔭 p₀ hp (hmem R i1 i2 i3 ψ i4 hψ 𝔭 hp)
  · intro hface R i1 i2 i3 ψ i4 hψ 𝔭 hp
    exact chartTriv_of_face f Λ ψ hψ z₀ h0 𝔭 p₀ hp hface

end KLOS.AV.Seesaw

end
