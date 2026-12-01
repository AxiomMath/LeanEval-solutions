module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Gen
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom

set_option maxSynthPendingDepth 3

/-!
# Spreading out (leaves of leaves B and C)

* `exists_spread`: a `K`-point of the generic line of `U₀ ⊆ 𝔸¹_R` is a section over an open of
  `Spec R` (`K = Frac R`).
* `exists_open_pic_vanish`: a line bundle on `T'` that is trivial on the generic fibre over
  `Spec R` is trivial over `q⁻¹ D(h)` for some `h ≠ 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Ji

/-- A `K`-point `a` of `U₁ = U₀ ×_{𝔸¹_R} 𝔸¹_K` (a section of `U₁ → Spec K`) is, for `a = p/q`,
the generic point of a section `s : V ⟶ U₀` of `U₀ ⟶ Spec R` over an open `V ⊆ Spec R`. -/
theorem exists_spread (R : Type u) [CommRing R] [IsDomain R] {U0 : Scheme.{u}}
    (j0 : U0 ⟶ Spec (CommRingCat.of R[X])) [IsOpenImmersion j0]
    (a : Spec (CommRingCat.of (FractionRing R)) ⟶ pullback j0 (specFK R))
    (ha : a ≫ pullback.snd j0 (specFK R) ≫ specPrK R = 𝟙 _) :
    ∃ (V : Scheme.{u}) (ι : V ⟶ Spec (CommRingCat.of R)) (_ : IsOpenImmersion ι)
      (s : V ⟶ U0) (η : Spec (CommRingCat.of (FractionRing R)) ⟶ V),
      s ≫ j0 ≫ specPr R = ι ∧ η ≫ s = a ≫ pullback.fst j0 (specFK R) := by
  classical
  set K := FractionRing R
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (a ≫ pullback.snd j0 (specFK R))
  have hψ1 : CommRingCat.ofHom (algebraMap K K[X]) ≫ ψ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, Spec.map_id]
    simpa [specPrK, ← Category.assoc, hψ] using ha
  have hψC : ∀ x : K, ψ (C x) = x := fun x => by
    have := congrArg (fun g => g x) (congrArg (fun g => g.hom) hψ1)
    simpa using this
  obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (A := R) (ψ (X : K[X]))
  have hq0 : algebraMap R K q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (nonZeroDivisors.ne_zero hq)
  have hunit : IsUnit (algebraMap R K q) := hq0.isUnit
  let θ : Localization.Away q →+* K := IsLocalization.Away.lift q hunit
  have hθ : θ.comp (algebraMap R (Localization.Away q)) = algebraMap R K :=
    IsLocalization.lift_comp _
  let t : Localization.Away q :=
    algebraMap R _ p * IsLocalization.Away.invSelf q
  let φ : R[X] →+* Localization.Away q := (Polynomial.aeval t).toRingHom
  have hφC : ∀ x : R, φ (C x) = algebraMap R _ x := fun x => by simp [φ]
  have hθt : θ t = ψ X := by
    have hpq' : algebraMap R K p / algebraMap R K q = ψ X := hpq
    rw [← hpq']
    have e : ∀ x : R, θ (algebraMap R _ x) = algebraMap R K x := fun x => by
      simpa using congrArg (fun g => g x) hθ
    have h1 : θ (IsLocalization.Away.invSelf q) * algebraMap R K q = 1 := by
      have := congrArg θ (IsLocalization.Away.mul_invSelf q)
      rw [map_mul, e, map_one] at this
      rwa [mul_comm]
    simp only [t, map_mul, e]
    rw [eq_div_iff hq0]
    calc _ = algebraMap R K p * (θ (IsLocalization.Away.invSelf q) * algebraMap R K q) := by ring
      _ = _ := by rw [h1, mul_one]
  have hcomp : θ.comp φ = ψ.hom.comp (Polynomial.mapRingHom (algebraMap R K)) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [hφC, ← hθ, hψC]
    · simp [φ, hθt]
  set σ0 : Spec (CommRingCat.of (Localization.Away q)) ⟶ Spec (CommRingCat.of R[X]) :=
    Spec.map (CommRingCat.ofHom φ) with hσ0
  set η0 : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (Localization.Away q)) :=
    Spec.map (CommRingCat.ofHom θ) with hη0
  have hring : CommRingCat.ofHom φ ≫ CommRingCat.ofHom θ =
      CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R K)) ≫ ψ := by
    ext1; exact hcomp
  have hηpt : η0 ≫ σ0 = a ≫ pullback.fst j0 (specFK R) ≫ j0 := by
    rw [pullback.condition, ← Category.assoc a, ← hψ, hσ0, hη0, ← Spec.map_comp, hring,
      Spec.map_comp]
    rfl
  have hσpr : σ0 ≫ specPr R = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away q))) := by
    rw [hσ0, specPr, ← Spec.map_comp]
    congr 1
    ext1
    exact RingHom.ext fun x => hφC x
  let Vo : (Spec (CommRingCat.of (Localization.Away q))).Opens := σ0 ⁻¹ᵁ j0.opensRange
  have hη : Set.range η0 ⊆ Set.range Vo.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    show σ0 (η0 y) ∈ Set.range j0
    have : σ0 (η0 y) = (a ≫ pullback.fst j0 (specFK R) ≫ j0) y := by
      rw [← hηpt]; rfl
    rw [this]
    exact ⟨_, rfl⟩
  have hs : Set.range (Vo.ι ≫ σ0) ⊆ Set.range j0 := by
    rintro _ ⟨y, rfl⟩
    have : Vo.ι y ∈ Vo := y.2
    exact this
  refine ⟨Vo, Vo.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away q))),
    inferInstance, IsOpenImmersion.lift j0 (Vo.ι ≫ σ0) hs, IsOpenImmersion.lift Vo.ι η0 hη, ?_, ?_⟩
  · rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, hσpr]
  · rw [← cancel_mono j0, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
      IsOpenImmersion.lift_fac, hηpt, Category.assoc]

end KLOS.Ji

end
